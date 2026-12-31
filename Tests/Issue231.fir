import [Compiler/Scanner]


main():
    checkError("type Foo:\n    A,\n    B\n\nmain(): ()\n")
    checkError("main():\n    f)\n")


checkError(input: Str):
    let (tokens, error) = tokenize("test", input)
    if error is Option.Some(error):
        panic(error.toStr())

    match try(\(): scan[row[]](tokens)):
        Result.Err(~ScannerError(line, col, msg)):
            print("`line + 1`:`col + 1`: `msg`")
        Result.Ok(_): panic("Expected a scanner error")

# expected stdout:
# 2:6: unexpected token ','
# 2:6: unexpected token ')'
