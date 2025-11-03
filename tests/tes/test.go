package main

import "fmt"

func foo(x int) (int, int, int) {return x, x, x}


func main() {
	var a, b, c = foo(1)
	fmt.Print(a)

}
