CC ?= cc
CFLAGS ?= -std=c99 -O2 -Wall -Wextra -Werror

# Auto-detect unpacked consumer release bundle (../../include) vs repository checkout
INC_FLAGS := $(if $(wildcard ../../include/noble_npkg.h),-I../../include,-I../../tools/noble-pack/include -I../../tools/noble-crypto-so/include)
NPKG ?= ../../lib/libnoble_crypto.npkg

.PHONY: all run clean

all: demo

demo: demo.c
	$(CC) $(CFLAGS) $(INC_FLAGS) demo.c -o demo

run: demo
	./demo "$(NPKG)"

clean:
	rm -f demo
