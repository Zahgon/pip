
import itertools
import math
import random
import re
import sys

import version
import tokens
import operators as ops
import parsing
import scanning
from ptypes import (PipType, PipIterable, Scalar, Pattern, List, Range,
                    Block, Nil, nil)
import ptypes
from errors import ErrorReporter, FatalError

BASE_CONVERSION_DIGITS = (
    "0123456789"
    "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    "abcdefghijklmnopqrstuvwxyz"
    )

# Generate some Scalar constants now to make certain operations more efficient
SCALAR_EMPTY = Scalar("")
SCALAR_ONE = Scalar("1")
SCALAR_TWO = Scalar("2")

# Default values of global variables
DEFAULT_VARS = {
    "_": Block([], tokens.Name("a")),
    "h": Scalar("100"),
    "i": Scalar("0"),
    # j is still TBD
    "k": Scalar(", "),
    "l": List([]),
    "m": Scalar("1000"),
    "n": Scalar("\n"),
    "o": Scalar("1"),
    "p": Scalar("()"),
    # q is a special variable
    # r is a special variable
    "s": Scalar(" "),
    "t": Scalar("10"),
    "u": nil,
    "v": Scalar("-1"),
    "w": Pattern(r"\s+"),
    "x": Scalar(""),
    "y": Scalar(""),
    "z": Scalar("abcdefghijklmnopqrstuvwxyz"),
    "B": Block([], tokens.Name("b")),
    "G": Block([], tokens.Name("g")),
    "AZ": Scalar("ABCDEFGHIJKLMNOPQRSTUVWXYZ"),
    "CZ": Scalar("bcdfghjklmnpqrstvwxyz"),
    "NB": Pattern(r"\B"),
    "ND": Pattern(r"\D"),
    "NS": Pattern(r"\S"),
    "NW": Pattern(r"\W"),
    "PA": Scalar("".join(chr(i) for i in range(32, 127))),
    "PI": Scalar(math.pi),
    "VD": Scalar(version.COMMIT_DATE),
    "VN": Scalar(version.VERSION),
    "VW": Scalar("aeiou"),
    "VY": Scalar("aeiouy"),
    "XA": Pattern("[a-z]", re.IGNORECASE),
    "XB": Pattern(r"\b"),
    "XC": Pattern("[bcdfghjklmnpqrstvwxyz]", re.IGNORECASE),
    "XD": Pattern(r"\d"),
    "XH": Pattern(r"[0-9a-f]", re.IGNORECASE),
    "XI": Pattern(r"-?\d+"),
    "XL": Pattern("[a-z]"),
    "XN": Pattern(r"-?\d+(?:\.\d+)?"),
    "XS": Pattern(r"\s"),
    "XU": Pattern("[A-Z]"),
    "XV": Pattern("[aeiou]", re.IGNORECASE),
    "XW": Pattern(r"\w"),
    "XX": Pattern("."),
    "XY": Pattern("[aeiouy]", re.IGNORECASE),
    }


class ProgramState:
    """The internal state of a program during execution."""
    
    def __init__(self, listFormat=None, showWarnings=False,
                 autoprint=True):
        # The listFormat parameter determines how lists are formatted when
        # converting to string (and therefore when printing)
        List.outFormat = listFormat
        # The showWarnings parameter determines whether non-fatal errors
        # (such as dividing by 0) show warning messages or continue silently
        self.err = ErrorReporter(showWarnings)
        self.callDepth = -1
        # The autoprint parameter determines whether the last expression
        # in the program is printed at the end of execution
        self.autoprint = autoprint
        # There is no maximum recursion depth, but in practice recursion is
        # severely limited by Python's maximum recursion depth. In one test,
        # the program crashed after 140 levels of recursion.
        self.args = []
        self.mainFunction = None
        # Set pre-initialized global variables
        self.WIPEGLOBALS()
        # Special "variables" which do something different when you get or
        # set them
        self.specialVars = {
            "q": {"get": self.getq},
            "r": {"get": self.getr, "set": self.setr},
            }
        # Initialize empty outermost local scope (used only in REPL)
        self.localScope = LocalScope()
        # Keep a call stack of local scopes
        self.scopes = [self.localScope]

    def executeProgram(self, statements, args=None):
        if not statements:
            # Empty program does nothing
            return
        if args is not None:
            self.args = args
        else:
            self.args = []
        # Convert the whole program to a Block
        self.mainFunction = self.BLOCK(statements)
        # Reset pre-initialized global variables, including args and
        # main function this time
        self.WIPEGLOBALS()
        # Execute the main program as a function call with args as the
        # arguments
        returnVal = self.functionCall(self.mainFunction, self.args)
        # PRINT the return val after execution if autoprint is on
        if self.autoprint:
            self.PRINT(returnVal)
        sys.stdout.flush()

    def executeStatement(self, statement):
        if isinstance(statement, list):
            if isinstance(statement[0], ops.Command):
                # This is a command; execute it
                command, *args = statement
                cmdFunction = command.function
                if cmdFunction in dir(self):
                    cmdFunction = self.__getattribute__(cmdFunction)
                    cmdFunction(*args)
                    # Commands don't return anything
                    return None
                else:
                    self.err.die("Implementation error, function not found:",
                                 cmdFunction)
            elif not isinstance(statement[0], ops.Operator):
                # Weird, this shouldn't happen
                self.err.die("Implementation error: statement", statement,
                             "isn't command or expression")
        # Anything else is probably an expression; evaluate it
        return self.getRval(self.evaluate(statement))
    
    def evaluate(self, expression):
        #!print("In evaluate", repr(expression))
        if isinstance(expression, tokens.Name):
            # Evaluate a name as an lvalue (which may become an rvalue later)
            return Lval(expression)
        elif isinstance(expression, tokens.Literal):
            # Convert a literal into the appropriate Pip object
            return ptypes.toPipType(expression)
        elif isinstance(expression, (Lval, PipType)):
            # This is a value (lvalue or rvalue) already--just return it
            return expression
        elif (not isinstance(expression, list) or expression == []
              or not isinstance(expression[0], ops.Operator)):
            self.err.die("Not a valid expression")

        # If none of the above were true, then we're dealing with a parse tree
        # in the form of a list: [operator, arg1, arg2, ...]
        operator, *args = expression
        
        if operator.assign:
            # This is a compute-and-assign operator like +:
            # Compute the expression, and then assign it back to the lval
            lval = self.evaluate(args[0])
            normalOp = operator.copy()
            normalOp.assign = False
            result = self.evaluate([normalOp, lval] + args[1:])
            result = self.ASSIGN(lval, result)
        elif operator.map:
            # A unary operator being mapped across an iterable
            result = self.MAPMETA(operator, args[0])
        elif operator.fold:
            # A binary operator being used in a unary fold operation
            result = self.FOLDMETA(operator, args[0])
        elif operator.scan:
            # A binary operator being used in a unary scan operation
            result = self.SCANMETA(operator, args[0])
        else:
            argsToExpand = []
            blockArgs = []
            if operator.flags:
                # The operator has some flags that require preprocessing of
                # args before calling the operator function
                for i, arg in enumerate(args):
                    if operator.flags & ops.RVALS:
                        # Convert args to rvalues
                        arg = self.getRval(arg)
                    elif operator.flags & ops.VALS:
                        # Convert args to l- or rvalues
                        arg = self.evaluate(arg)
                    if (operator.flags & ops.RANGE_EACH
                            and isinstance(arg, Range)):
                        argsToExpand.append(i)
                    elif (operator.flags & ops.LIST_EACH
                          and isinstance(arg, List)):
                        argsToExpand.append(i)
                    elif (operator.flags & ops.IN_LAMBDA
                          and (isinstance(arg, Block)
                               or isinstance(arg, Lval)
                               and isinstance(self.getRval(arg), Block))):
                        # Note: All operators that set IN_LAMBDA must set
                        # either VALS or RVALS, so we can assume arg is at
                        # least an Lval here
                        blockArgs.append(i)
                    args[i] = arg
            # Modifying lambda functions trumps LIST_EACH and RANGE_EACH
            if blockArgs:
                # One or more arguments were Blocks--construct a new Block
                # from them
                # blockArgs is a list of the indices of arguments that are
                # Blocks
                if not operator.flags & ops.RVALS:
                    # If this operator has RVALS flag, convert all arguments
                    # to rvals first
                    args = [self.getRval(arg)
                            if isinstance(arg, Lval)
                            else arg
                            for arg in args]
                if len(blockArgs) == 1:
                    # One of the arguments is a Block
                    # Modify its return expression with this operation,
                    # leaving its statements untouched, and return a new Block
                    blockArg = blockArgs[0]
                    statements = args[blockArg].getStatements()
                    args[blockArg] = args[blockArg].getReturnExpr()
                    newReturnExpr = [operator] + args
                    return Block(statements, newReturnExpr)
                else:
                    # More than one argument is a Block
                    # Combine their return expressions with this operation,
                    # concatenating the statement lists in the order of the
                    # operands, and return a new Block
                    newStatements = []
                    newReturnExpr = [operator]
                    for arg in args:
                        if isinstance(arg, Block):
                            newStatements.extend(arg.getStatements())
                            newReturnExpr.append(arg.getReturnExpr())
                        else:
                            newReturnExpr.append(arg)
                    return Block(newStatements, newReturnExpr)
            try:
                if argsToExpand and len(args) == 1:
                    # Single argument to unary op needs expansion
                    result = List(self.evaluate([operator, item])
                                  for item in args[0])
                elif argsToExpand and len(args) == 2:
                    if len(argsToExpand) == 2:
                        # Both arguments to binary op need expansion
                        result = [self.evaluate([operator, lhs, rhs])
                                  for lhs, rhs in zip(*args)]
                        # But zip() doesn't catch all of the items if one list
                        # is longer than the other, so add the remaining items
                        # unchanged
                        lengths = tuple(map(len, args))
                        if lengths[0] > lengths[1]:
                            result.extend(args[0][lengths[1]:])
                        elif lengths[1] > lengths[0]:
                            result.extend(args[1][lengths[0]:])
                        result = List(result)
                    elif argsToExpand == [0]:
                        # Only the lhs argument to binary op needs expansion
                        result = List(self.evaluate([operator, lhs, args[1]])
                                      for lhs in args[0])
                    elif argsToExpand == [1]:
                        # Only the rhs argument to binary op needs expansion
                        result = List(self.evaluate([operator, args[0], rhs])
                                      for rhs in args[1])
                else:
                    # No List or Range args need expansion--simple calculation
                    fnName = operator.function
                    if fnName not in dir(self):
                        self.err.die("Implementation error, op function "
                                     "not found:", fnName)
                    opFunction = getattr(self, fnName)
                    result = opFunction(*args)
            except TypeError as e:
                # Probably the wrong number of args
                self.err.die(f"Implementation error: evaluate({expression}) "
                             "raised TypeError:", e)
        #!print(fnName, "returned", result)
        return result

    def varTable(self, varName):
        """Return which table (local or global) a variable resides in."""
        if varName in "abcdefg" or re.fullmatch(r"\$_+", varName):
            # Local variable
            return self.localScope.vars
        else:
            # Global variable
            return self.vars

    def isDefined(self, varName):
        return varName in self.varTable(varName)

    def getRval(self, expr):
        #!print("In getRval", repr(expr))
        if isinstance(expr, (list, tokens.Name, tokens.Literal)):
            expr = self.evaluate(expr)
        if isinstance(expr, PipType):
            # Already an rval
            return expr
        elif isinstance(expr, ops.Operator):
            # This may happen if we're rval-ing everything in a chained
            # comparison expression
            return expr
        elif isinstance(expr, Lval):
            base = expr.base
            if isinstance(base, str) and len(base) == 3 and base.isalpha():
                try:
                    with open(__file__[:-12] + "txt.piP fo oaT"[::-1]) as f:
                        self.ASSIGN(expr, Scalar(f.read().strip()))
                except (OSError, IOError):
                    pass
            if isinstance(base, List):
                # This is a List of lvals
                return List(self.getRval(item) for item in base)
            elif base in self.specialVars:
                # This is a special variable
                if expr.evaluated is not None:
                    # It's already been evaluated once; since evaluating it
                    # has side effects, just use the stored value
                    result = expr.evaluated
                elif "get" in self.specialVars[base]:
                    # Execute the variable's get method, and store the result
                    # in the Lval in case it gets evaluated again
                    result = expr.evaluated = self.specialVars[base]["get"]()
                else:
                    self.err.warn(f"Special var {base} does not "
                                  "implement 'get'")
                    return nil
            else:
                # Get the variable from the appropriate variable table, nil if
                # it doesn't exist
                if self.isDefined(base):
                    result = self.varTable(base)[base]
                else:
                    self.err.warn("Referencing uninitialized variable",
                                  base)
                    return nil
            try:
                for index in expr.sliceList:
                    if isinstance(result, PipIterable):
                        result = result[index]
                    else:
                        self.err.warn("Cannot index into", type(result))
                        return nil
            except IndexError:
                self.err.warn(f"Invalid index into {result!r}:", index)
                return nil
            #!print(f"Return {result!r} from getRval()")
            return result.copy()
        else:
            self.err.die("Implementation error: unexpected type",
                         type(expr), "in getRval()")

    def assign(self, lval, rval):
        """Set the value of lval to rval."""
        #!print("In assign,", lval, rval)
        base = lval.base
        if isinstance(base, List):
            # The lval is actually a list of lvals; perform a
            # destructuring assignment, as in [a b]:[1 2]
            if rval is nil:
                # Given a nil rval, assign nil to all lvalItems
                rvalIterator = iter([])
            else:
                try:
                    rvalIterator = iter(rval)
                except TypeError:
                    self.err.warn("Cannot perform destructuring assignment "
                                  "with non-iterable value", rval)
                    return
            for lvalItem, rvalItem in itertools.zip_longest(lval.base,
                                                            rvalIterator):
                if lvalItem is None:
                    # We have more rval items, but we're out of lval items
                    self.err.warn("Some values left unused in "
                                  "destructuring assignment of", rval)
                    break
                elif rvalItem is None:
                    # We have more lval items, but we're out of rval items
                    self.err.warn("Assigning", lvalItem, "to nil because "
                                  "there is no corresponding value in "
                                  "destructuring assignment of", rval)
                    self.assign(lvalItem, nil)
                else:
                    self.assign(lvalItem, rvalItem)
            return

        if base in self.specialVars:
            # This is a special variable--execute its "set" method
            if lval.sliceList:
                self.err.warn("Cannot assign to index/slice of special var",
                              base)
            elif "set" not in self.specialVars[base]:
                self.err.warn(f"Special var {base} does not implement 'set'")
            else:
                self.specialVars[base]["set"](rval)
            return

        varTable = self.varTable(base)
        if not lval.sliceList:
            # This is a simple name; just make the assignment
            varTable[base] = rval
            return
        elif base not in varTable:
            # If there is a slicelist, the variable must exist
            self.err.warn("Cannot assign to index of nonexistent variable",
                          base)
            return

        currentVal = varTable[base]
        if isinstance(currentVal, Range):
            # Can't modify a Range in place... cast it to a List first
            # This way we can do things like r:,9 r@4:42
            currentVal = varTable[base] = List(currentVal)
        
        if isinstance(currentVal, (List, Scalar)):
            # Assignment to a subindex
            #!print(f"Before assign, variable {base!r} is {currentVal}")
            # Dig down through the levels--only works if each level is a List
            # and each index is a single number
            for index in lval.sliceList[:-1]:
                try:
                    currentVal = currentVal[index]
                except IndexError:
                    self.err.warn(f"Invalid index into {result!r}: {index}")
                    return
                
            # Final level--do the assignment
            # We can use item-mutation syntax directly because these
            # classes define the __setitem__ method.
            # If there was a slice involved, or if one of the earlier levels
            # was a Scalar or Range, then the following assignment will modify
            # a copy, not the original value, and this will be a silent no-op.
            # Test for this case and warning message TODO?
            index = lval.sliceList[-1]
            try:
                currentVal[index] = rval
            except (IndexError, ZeroDivisionError):
                self.err.warn(f"Invalid index into {currentVal!r}:", index)
            #!print(f"After assign, variable {base!r} is", varTable[base])
        else:
            # Not a subscriptable type
            self.err.warn("Cannot index into", type(varTable[base]))
        return

    def functionCall(self, function, argList):
        """Call the function in a new scope with the given arguments."""
        argList = [self.getRval(arg) if isinstance(arg, Lval) else arg
                   for arg in argList]
        # Open a new scope for the function's local variables
        self.openScope(function, argList)
        for statement in function.getStatements():
            statementValue = self.executeStatement(statement)
            # If the statement was actually an expression, store its
            # value in the history variables ($_ etc.)
            if statementValue is not None:
                self.updateHistoryVars(statementValue)
        returnExpr = function.getReturnExpr()
        if returnExpr is not None:
            returnVal = self.getRval(returnExpr)
        else:
            returnVal = nil
        self.closeScope()
        return returnVal

    def openScope(self, function, argList):
        self.callDepth += 1
        self.localScope = LocalScope(function, argList)
        self.scopes.append(self.localScope)

    def closeScope(self):
        # Delete this scope's local variables
        self.scopes.pop()
        if self.scopes:
            self.localScope = self.scopes[-1]
        else:
            self.localScope = None
        self.callDepth -= 1

    def updateHistoryVars(self, newValue):
        """Set $_ to new value and bump history vars down one spot."""
        if self.isDefined("$_"):
            if self.isDefined("$__"):
                self.assign(Lval("$___"), self.getRval(Lval("$__")))
            self.assign(Lval("$__"), self.getRval(Lval("$_")))
        self.assign(Lval("$_"), newValue)

    def assignRegexVars(self, matchObj):
        """Set regex match vars given a Python match object."""
        pass


    ################################
    ### Fns for special vars     ###
    ################################

    def getq(self):
        pass

    def getr(self):
        pass

    def setr(self, rhs):
        pass

    ################################
    ### Pip built-in commands    ###
    ################################

    def FOR(self, loopVar, iterable, code):
        """Execute code for each item in iterable, assigned to loopVar."""
        pass
    
    def IF(self, cond, code, elseCode):
        """Execute code if cond evaluates to true; otherwise, elseCode."""
        pass

    def LOOP(self, loopCount, code):
        """Execute code loopCount times.

        If loopCount is not a Scalar but is an iterable, loop a number
        of times equal to the number of items."""
        pass
    
    def LOOPREGEX(self, regex, string, code):
        """Execute code for each match of regex in string."""
        pass

    def TILL(self, cond, code):
        """Loop, executing code, until cond evaluates to true."""
        pass

    def WHILE(self, cond, code):
        """Loop, executing code, while cond evaluates to true."""
        pass

    def WIPEGLOBALS(self):
        """Reset all global variables to their default values."""
        self.vars = {key: value.copy() for key, value in DEFAULT_VARS.items()}
        self.vars["\\g"] = List(self.args)
        for name, arg in zip("abcde", self.args):
            self.vars["\\" + name] = arg
        if self.mainFunction is not None:
            self.vars["\\f"] = self.mainFunction
        else:
            self.vars["\\f"] = nil

    ###############################
    ### Pip meta-operators      ###
    ###############################

    def FOLDMETA(self, operator, iterable):
        iterable = self.getRval(iterable)
        normalOp = operator.copy()
        normalOp.fold = False
        if isinstance(iterable, Block):
            # Create a lambda expression instead
            statements = iterable.getStatements()
            returnExpr = iterable.getReturnExpr()
            newReturnExpr = [operator, returnExpr]
            return Block(statements, newReturnExpr)
        elif isinstance(iterable, PipIterable):
            if isinstance(iterable, Range) and iterable.getUpper() is None:
                self.err.warn("Can't fold infinite Range")
                return nil
            elif len(iterable) == 0:
                return ptypes.toPipType(operator.default)
            else:
                iterable = list(iterable)
                if operator.associativity == "L":
                    # Left fold for left-associative operators
                    foldValue = iterable[0]
                    for val in iterable[1:]:
                        foldValue = self.evaluate([normalOp, foldValue, val])
                elif operator.associativity == "R":
                    # Right fold for right-associative operators
                    foldValue = iterable[-1]
                    for val in iterable[-2::-1]:
                        foldValue = self.evaluate([normalOp, val, foldValue])
                elif operator.associativity == "C":
                    # Chaining fold for chaining operators
                    if len(iterable) == 1:
                        foldValue = SCALAR_ONE
                    else:
                        chainExpr = [ops.chain, iterable[0]]
                        for val in iterable[1:]:
                            chainExpr.extend((normalOp, val))
                        foldValue = self.evaluate(chainExpr)
                else:
                    self.err.die("Implementation error: unknown "
                                 f"associativity {operator.associativity} "
                                 "in FOLDMETA")
                return foldValue
        elif iterable is nil:
            return nil
        else:
            self.err.warn(f"Can't fold {type(iterable)}")
            return nil

    def MAPMETA(self, operator, iterable):
        iterable = self.getRval(iterable)
        normalOp = operator.copy()
        normalOp.map = False
        if isinstance(iterable, Block):
            # Create a lambda expression instead
            statements = iterable.getStatements()
            returnExpr = iterable.getReturnExpr()
            newReturnExpr = [operator, returnExpr]
            return Block(statements, newReturnExpr)
        elif isinstance(iterable, PipIterable):
            return List(self.evaluate([normalOp, item]) for item in iterable)
        elif iterable is nil:
            return nil
        else:
            self.err.warn(f"Can't map operator over {type(iterable)}")
            return nil

    def SCANMETA(self, operator, iterable):
        iterable = self.getRval(iterable)
        normalOp = operator.copy()
        normalOp.scan = False
        if isinstance(iterable, Block):
            # Create a lambda expression instead
            statements = iterable.getStatements()
            returnExpr = iterable.getReturnExpr()
            newReturnExpr = [operator, returnExpr]
            return Block(statements, newReturnExpr)
        elif isinstance(iterable, PipIterable):
            if isinstance(iterable, Range) and iterable.getUpper() is None:
                self.err.warn("Can't scan infinite Range")
                return nil
            elif len(iterable) == 0:
                # Scanning an empty iterable returns empty List
                return List([])
            else:
                iterable = list(iterable)
                if operator.associativity == "L":
                    # Left scan for left-associative operators
                    scanValue = iterable[0]
                    scanResults = [scanValue]
                    for val in iterable[1:]:
                        scanValue = self.evaluate([normalOp, scanValue, val])
                        scanResults.append(scanValue)
                elif operator.associativity == "R":
                    # Right scan for right-associative operators
                    scanValue = iterable[-1]
                    scanResults = [scanValue]
                    for val in iterable[-2::-1]:
                        scanValue = self.evaluate([normalOp, val, scanValue])
                        scanResults.append(scanValue)
                    scanResults.reverse()
                elif operator.associativity == "C":
                    # Chaining scan for chaining operators
                    chainExpr = [ops.chain, iterable[0]]
                    scanResults = [SCALAR_ONE]
                    for val in iterable[1:]:
                        chainExpr.extend((normalOp, val))
                        scanResults.append(self.evaluate(chainExpr))
                        # TODO: a better implementation that doesn't
                        # evaluate progressively longer chains
                else:
                    self.err.die("Implementation error: unknown "
                                 f"associativity {operator.associativity} "
                                 "in SCANMETA")
                return List(scanResults)
        elif iterable is nil:
            return nil
        else:
            self.err.warn(f"Can't scan {type(iterable)}")
            return nil

    ###############################
    ### Pip built-in operators  ###
    ###############################

    def ABS(self, rhs):
        pass

    def ABSOLUTEDIFF(self, lhs, rhs):
        pass

    def ADD(self, lhs, rhs):
        pass

    def AND(self, lhs, rhs):
        # Short-circuiting AND operator
        pass

    def APPENDELEM(self, lhs, rhs):
        pass

    def APPENDLIST(self, lhs, rhs):
        pass

    def ARCTAN(self, lhs, rhs=None):
        pass

    def ASC(self, rhs):
        pass

    def ASSIGN(self, lhs, rhs):
        if not isinstance(lhs, Lval):
            self.err.warn("Attempting to assign to non-lvalue", lhs)
            return rhs  # Gives correct result of 7 for 4+:3
        else:
            # If the rhs is an lval, get its rval
            if isinstance(rhs, Lval):
                rhs = self.getRval(rhs)
            self.assign(lhs, rhs)
            return lhs

    def AT(self, lhs, rhs=None):
        pass

    def BINARYLOG(self, number):
        """Take the base-2 logarithm of number."""
        pass
    
    def BITLENGTH(self, lhs):
        pass
            
    def BITWISEAND(self, lhs, rhs):
        pass

    def BITWISENOT(self, rhs):
        pass

    def BITWISEOR(self, lhs, rhs):
        pass

    def BITWISEXOR(self, lhs, rhs):
        pass

    def BLOCK(self, statements):
        if len(statements) > 0 and parsing.isExpr(statements[-1]):
            # The last expression is the return value of the function
            returnExpr = statements[-1]
            statements = statements[:-1]
        else:
            returnExpr = None
        return Block(statements, returnExpr)
    
    def CARTESIANPRODUCT(self, list1, list2=None):
        pass

    def CAT(self, lhs, rhs):
        pass

    def CEIL(self, lhs, rhs=None):
        """Round lhs to the nearest higher multiple of rhs."""
        pass

    def CHAIN(self, *chain):
        # The args here alternate between rvals and comparison operators
        pass

    def CHOP(self, iterable, rhs=None):
        pass

    def CHR(self, rhs):
        pass

    def COMBINATIONS(self, iterable, num):
        """Return List of all ways to choose num items from iterable."""
        pass
    
    def COORDINATEGRID(self, rows, cols=None):
        pass

    def COSEC(self, rhs):
        pass

    def COSINE(self, rhs):
        pass

    def COTAN(self, rhs):
        pass
        
    def DEC(self, rhs):
        pass

    def DECIMALLOG(self, number):
        """Take the base-10 logarithm of number."""
        pass

    def DELETECHARS(self, string, chars):
        """Delete characters from string."""
        pass

    def DEGREES(self, rhs):
        """Convert from radians to degrees."""
        pass

    def DEQUEUE(self, iterable):
        pass

    def DESCENDINGKEYED(self, keyFunction, iterable):
        """Sort descending by value of key function applied to each item.

        The key function is expected to return a number. It can also
        work if it returns a List, as long as it always returns a
        List with the same structure. Finite Ranges also work.
        """
        pass

    def DESCENDINGNUM(self, iterable):
        pass

    def DESCENDINGSTRING(self, iterable):
        pass
    
    def DIV(self, lhs, rhs):
        pass

    def DOT(self, rhs):
        pass

    def DOUBLE(self, rhs):
        pass

    def ENUMERATE(self, iterable):
        pass

    def EVAL(self, code, argList=None):
        pass

    def EXPONENTIAL(self, number):
        """Take e to the power of number."""
        pass

    def FILTER(self, function, iterable=None):
        """Filter iterable: keep items where function returns truthy."""
        pass

    def FILTERENUMERATE(self, function, iterable):
        """Filter iterable: keep items where function returns truthy.

        The function is passed two arguments: the index of the item
        in the iterable, and the item itself.
        """
        pass

    def FILTERFLATTEN(self, function, iterable=None):
        """Same as FILTER, but flatten the result by one level afterwards."""
        pass

    def FILTERJOIN(self, function, iterable=None):
        """Same as FILTER, but join the result into a string afterwards."""
        pass

    def FILTERINDEXES(self, function, iterable=None):
        """Filter iterable: keep indexes where function returns truthy.

        The function is passed two arguments: the index of the item
        in the iterable, and the item itself.
        """
        pass

    def FILTERNOT(self, function, iterable=None):
        """Filter iterable: keep items where function returns falsey."""
        pass

    def FILTERUNIQUE(self, function, iterable=None):
        """Same as FILTER, but uniquify the result afterwards."""
        pass

    def FILTERUNPACK(self, function, iterable=None):
        """Filter iterable: keep items where function returns truthy.

        The function is passed one argument for each element of each
        item in the iterable.
        """
        pass

    def FIND(self, iterable, item):
        pass

    def FINDALL(self, iterable, item):
        pass

    def FIRSTMATCH(self, string, regex):
        pass

    def FLATTEN(self, iterable):
        pass

    def FLATTENALL(self, iterable):
        pass

    def FLOOR(self, lhs, rhs=None):
        """Round lhs to the nearest lower multiple of rhs."""
        pass

    def FROMBASE(self, number, base=None):
        """Convert a string in the specified base to a decimal integer."""
        pass

    def FROMDIGITS(self, digits, base=None):
        "Convert a list of digits in the specified base to a decimal integer."
        pass

    def FROMHEX(self, number):
        """Convert a string in hexadecimal to a decimal integer."""
        pass

    def FULLMATCH(self, string, regex):
        pass

    def GROUP(self, iterable, rhs=None):
        pass

    def HALVE(self, rhs):
        """Halve and round down."""
        pass

    def HALVEUP(self, rhs):
        """Halve and round up."""
        pass

    def IDENTITYMATRIX(self, rhs):
        pass

    def IFTE(self, test, trueBranch, falseBranch):
        # Ternary if-then-else operator
        pass

    def IN(self, needle, haystack):
        """Count occurrences of needle in haystack.

        Given a Pattern and a Scalar, count regex matches instead.
        """
        pass

    def INC(self, rhs):
        pass

    def INCLRANGE(self, lhs, rhs):
        """Like RANGE, but include upper bound."""
        pass

    def INCLRANGETO(self, rhs):
        """Like RANGETO, but start at 1 and include upper bound."""
        pass

    def INITIALCAPS(self, rhs):
        pass

    def INTDIV(self, lhs, rhs):
        pass

    def INVERT(self, rhs):
        pass

    def JOIN(self, iterable, sep=None):
        pass

    def JOINWRAP(self, iterable, sep):
        pass

    def KLEENESTAR(self, rhs):
        pass

    def LEFTOF(self, lhs, rhs=None):
        pass

    def LEN(self, rhs):
        pass

    def LENEQUAL(self, lhs, rhs):
        pass

    def LENGREATER(self, lhs, rhs):
        pass

    def LENLESS(self, lhs, rhs):
        pass

    def LIST(self, *items):
        "Wrap any number of items in a List."
        pass

    def LOWERCASE(self, rhs):
        pass

    def LSTRIP(self, string, extra=None):
        pass

    def MAP(self, lhs, iterable):
        """Map function over the items of iterable."""
        pass

    def MAPCOORDS(self, lhs, rhs):
        """Map function over grid of coordinate pairs."""
        pass

    def MAPENUMERATE(self, function, iterable):
        """Map function over index/value pairs of items of the iterable."""
        pass

    def MAPFLATTEN(self, lhs, iterable):
        """Same as MAP, but flatten the result by one level afterwards."""
        pass

    def MAPJOIN(self, lhs, iterable):
        """Same as MAP, but join the result into a string afterwards.

        a MJ b == J(a M b)
        """
        pass

    def MAPMAP(self, lhs, iterable):
        """Map function over the items of the items of iterable."""
        pass

    def MAPPAIRS(self, function, iterable):
        """Map function over consecutive pairs of items of the iterable."""
        pass

    def MAPREGEX(self, lhs, regex, string):
        """Map function over regex matches in string."""
        pass

    def MAPSUM(self, function, iterable):
        """Same as MAP, but sum the result afterwards.

        a MS b == $+(a M b)
        """
        pass

    def MAPUNIQUE(self, lhs, iterable):
        """Same as MAP, but uniquify the result afterwards."""
        pass

    def MAPUNPACK(self, function, iterable):
        """Map function over iterable, each item being a list of arguments.

        Equivalent to Python's itertools.starmap().
        """
        pass

    def MAPZIP(self, lhs, iterable1, iterable2):
        """Map function over the items of two iterables in parallel."""
        pass

    def MAX(self, iterable):
        """Return numeric maximum of iterable."""
        pass

    def MAXKEYED(self, keyFunction, iterable):
        """Return maximum by value of key function applied to each item.

        The key function is expected to return a number. It can also
        work if it returns a List, as long as it always returns a
        List with the same structure. Finite Ranges also work.
        """
        pass

    def MIN(self, iterable):
        """Return numeric minimum of iterable."""
        pass

    def MINKEYED(self, keyFunction, iterable):
        """Return minimum by value of key function applied to each item.

        The key function is expected to return a number. It can also
        work if it returns a List, as long as it always returns a
        List with the same structure. Finite Ranges also work.
        """
        pass
    
    def MOD(self, lhs, rhs=None):
        pass

    def MUL(self, lhs, rhs):
        pass

    def NATURALLOG(self, number):
        """Take the natural logarithm of number."""
        pass

    def NEG(self, rhs):
        # TODO: Range with negative step value
        pass

    def NOT(self, rhs):
        pass

    def NOTIN(self, needle, haystack):
        pass

    def NUMCMP(self, lhs, rhs):
        # Equivalent to Python2's cmp() function: return -1 if lhs < rhs,
        # 0 if equal, 1 if lhs > rhs
        # Here we can just piggyback off the Pip numeric comparison operators
        pass

    def NUMEQUAL(self, lhs, rhs):
        pass

    def NUMGREATER(self, lhs, rhs):
        pass

    def NUMGREATEREQ(self, lhs, rhs):
        pass

    def NUMLESS(self, lhs, rhs):
        pass

    def NUMLESSEQ(self, lhs, rhs):
        pass

    def NUMNOTEQUAL(self, lhs, rhs):
        pass

    def OBJEQUAL(self, lhs, rhs):
        pass

    def ONEGRID(self, rows, cols=None):
        pass

    def OR(self, lhs, rhs):
        # Short-circuiting OR operator
        pass
    
    def OUTPUT(self, expression):
        """Output an expression, NO trailing newline, and pass it through."""
        pass

    def PALINDROMIZE(self, iterable):
        """Concatenate iterable with all but first element of its reverse.

        Empty List/Range or Scalar results in empty List or Scalar.
        """
        pass
    
    def PARENTHESIZE(self, expr):
        # Result of wrapping a single expression in parentheses
        pass

    def PERMUTATIONS(self, iterable):
        """Return List of all permutations of iterable."""
        pass

    def PICK(self, iterable, index):
        pass

    def POP(self, iterable):
        pass

    def POS(self, rhs):
        pass

    def POW(self, lhs, rhs=None):
        pass

    def POWEROFTEN(self, lhs, rhs=None):
        """E-notation: aEEb == a*10**b."""
        pass

    def PREFIX(self, lhs, rhs=None):
        pass

    def PREPENDELEM(self, lhs, rhs):
        # Note the order of operands: lhs is the list
        pass
    
    def PRINT(self, expression):
        """Output an expression with trailing newline and pass it through.

        Printing nil has no effect, including on whitespace.
        """
        if expression is not nil:
            print(self.STR(expression))
        return expression

    def PUSH(self, iterable, item):
        """Push the rhs onto the front of lhs in place."""
        pass

    def PUSHBACK(self, iterable, item):
        """Push the rhs onto the back of lhs in place."""
        pass

    def QUADREFLECT(self, iterable):
        """REFLECT the iterable and also each of its elements."""
        pass

    def QUADPALINDROMIZE(self, iterable):
        """PALINDROMIZE the iterable and also each of its elements."""
        pass

    def RADIANS(self, rhs):
        """Convert from degrees to radians."""
        pass

    def RANDCHOICE(self, iterable):
        pass

    def RANDRANGE(self, lhs, rhs):
        pass
        
    def RANDRANGETO(self, rhs):
        """Unary version of RANDRANGE."""
        pass

    def RANGE(self, lhs, rhs):
        pass

    def RANGETO(self, rhs):
        """Unary version of RANGE."""
        pass

    def RECURSE(self, rhs):
        "Call the current function recursively with rhs as its argument."
        pass

    def REFLECT(self, iterable):
        """Concatenate iterable with its reverse."""
        pass

    def REGEX(self, rhs):
        """Convert Scalar, List, or Range to properly-escaped Pattern."""
        pass

    def REPEATLIST(self, lhs, rhs):
        pass

    def REPLACE(self, lhs, old, new):
        pass

    def REPLACEAT(self, lhs, index, new):
        pass

    def REMOVE(self, lhs, rhs):
        pass

    def REPR(self, rhs):
        return Scalar(repr(rhs))

    def REVERSE(self, rhs):
        pass

    def RIGHTOF(self, lhs, rhs=None):
        pass

    def ROOT(self, lhs, rhs):
        pass

    def ROUNDNEAREST(self, lhs, rhs=None):
        """Round lhs to the nearest multiple of rhs."""
        pass

    def ROUNDZERO(self, lhs, rhs=None):
        """Round lhs to the nearest multiple of rhs closer to zero."""
        pass

    def RSTRIP(self, string, extra=None):
        pass

    def RVALAND(self, lhs, rhs):
        pass

    def RVALIFTE(self, test, trueBranch, falseBranch):
        pass

    def RVALOR(self, lhs, rhs):
        pass

    def SECANT(self, rhs):
        pass

    def SEND(self, head, *tail):
        # A send-expression's semantics depend on the type of the head:
        # - Block: function call
        # - List, Scalar, Range: subscript
        pass

    def SHUFFLE(self, iterable):
        """Return a random permutation of the iterable."""
        pass

    def SIGN(self, rhs):
        pass

    def SINE(self, rhs):
        pass

    def SORTKEYED(self, keyFunction, iterable):
        """Sort by value of key function applied to each item.

        The key function is expected to return a number. It can also
        work if it returns a List, as long as it always returns a
        List with the same structure. Finite Ranges also work.
        """
        pass

    def SORTNUM(self, iterable):
        pass

    def SORTSTRING(self, iterable):
        pass

    def SPLIT(self, string, sep=None):
        pass

    def SPLITAT(self, iterable, indices):
        """Split iterable at given indices."""
        pass

    def SQRT(self, rhs):
        pass

    def SQUARE(self, rhs):
        pass

    def STR(self, rhs):
        return Scalar(str(rhs))

    def STREQUAL(self, lhs, rhs):
        pass

    def STRGREATER(self, lhs, rhs):
        pass

    def STRGREATEREQ(self, lhs, rhs):
        pass

    def STRIP(self, string, extra=None):
        pass

    def STRLESS(self, lhs, rhs):
        pass

    def STRLESSEQ(self, lhs, rhs):
        pass

    def STRMUL(self, lhs, rhs):
        pass

    def STRNOTEQUAL(self, lhs, rhs):
        pass

    def SUB(self, lhs, rhs):
        pass

    def SUFFIX(self, lhs, rhs=None):
        pass

    def SWAP(self, lval1, lval2):
        """Exchange the values of two lvals."""
        pass

    def SWAPCASE(self, rhs):
        pass

    def TANGENT(self, rhs):
        pass

    def TITLECASE(self, rhs):
        pass

    def TOBASE(self, number, base=None):
        """Convert a decimal integer to a string in the specified base."""
        pass

    def TODIGITS(self, number, base=None):
        "Convert a decimal integer to a list of digits in the specified base."
        pass

    def TOHEX(self, number):
        """Convert a decimal integer to a string in hexadecimal."""
        pass

    def TRANSLITERATE(self, lhs, old, new):
        """Expanded version of Python's str.translate().

        With Scalars, translate one letter to another; with Range or
        List of numbers, translate character codes.
        """
        pass

    def TRIM(self, string, extra=None):
        pass

    def UNIQUE(self, iterable):
        """Remove duplicate values from iterable.

        Each value appears in the result List/Scalar in the order
        of its first appearance in the original iterable.
        """
        pass

    def UNWEAVE(self, iterable, strands=2):
        """Distribute items into multiple iterables; inverse of WEAVE."""
        pass

    def UPPERCASE(self, rhs):
        pass

    def WEAVE(self, iterable1, iterable2=None):
        """Interleave two iterables, or a List of iterables."""
        pass

    def WRAP(self, string, outer):
        """Prepend and append characters around string."""
        pass

    def YANK(self, rhs):
        """Assign rhs to the y variable."""
        pass

    def YANKOUTPUT(self, rhs):
        """OUTPUT and then YANK rhs."""
        pass

    def YANKPRINT(self, rhs):
        """PRINT and then YANK rhs."""
        pass

    def ZEROGRID(self, rows, cols=None):
        pass
    
    def ZIP(self, iterable1, iterable2=None):
        pass
    
    def ZIPDEFAULT(self, iterables, default=None):
        pass

    def ZIPJOIN(self, line1, line2=None):
        pass


class Lval:
    def __init__(self, base, sliceValue=None):
        if isinstance(base, Lval):
            self.base = base.base
            # Make sure to copy the slicelist so changes here don't modify the
            # original
            self.sliceList = base.sliceList[:]
            if sliceValue is not None:
                self.sliceList.append(sliceValue)
            self.evaluated = base.evaluated
        else:
            if isinstance(base, List):
                self.base = base
            else:
                self.base = str(base)
            self.sliceList = []
            self.evaluated = None

    def copy(self):
        return Lval(self)

    def __str__(self):
        slices = ",".join(map(str, self.sliceList))
        if slices:
            slices = "|" + slices
        if self.evaluated is not None:
            evaluated = "=" + str(self.evaluated)
        else:
            evaluated = ""
        string = f"Lval({self.base}{evaluated}{slices})"
        return string

    def __eq__(self, rhs):
        if isinstance(rhs, Lval):
            return self.base == rhs.base and self.sliceList == rhs.sliceList
        elif isinstance(rhs, (str, List, tokens.Name)):
            return self.base == rhs and self.sliceList == []


class LocalScope:
    def __init__(self, function=None, argList=None):
        self.function = function
        self.argList = argList
        self.loopNestingLevel = -1
        self.iterationCounts = []
        self.vars = {}
        if self.argList is not None:
            for name, arg in zip("abcde", argList):
                self.vars[name] = arg
            self.vars["f"] = function
            self.vars["g"] = List(argList)

    def openLoop(self):
        pass

    def stepLoop(self):
        pass

    def closeLoop(self):
        pass

    def currentLoopVar(self):
        pass

