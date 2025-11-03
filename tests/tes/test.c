#include <stdio.h>

int foo (int x) {
	printf("%d", x);
	return x;
}


int main () {
	int a;
	scanf("%d", &a);
	printf("%d", foo(a) + foo(a));
	a = 2;
	printf("%d", 1+a);
}
