CC ?= cc
CFLAGS ?= -std=c99 -O2 -Wall -Wextra -Werror

# Auto-detect unpacked consumer release bundle (../../include) vs repository checkout
INC_FLAGS := $(if $(wildcard ../../include/noble_npkg.h),-I../../include,-I../../tools/noble-pack/include -I../../tools/noble-crypto-so/include)
NPKG ?= ../../lib/libnoble_crypto.npkg
PARSE_NPKG ?= $(if $(wildcard ../../lib/libnoble_parse.npkg),../../lib/libnoble_parse.npkg,)
FAT_NPKG ?= $(if $(wildcard ../../lib/libnoble_crypto_fat.npkg),../../lib/libnoble_crypto_fat.npkg,)

.PHONY: all run clean

all: demo

demo: demo.c
	$(CC) $(CFLAGS) $(INC_FLAGS) demo.c -o demo

run: demo
	./demo "$(NPKG)" $(if $(PARSE_NPKG),"$(PARSE_NPKG)",) $(if $(FAT_NPKG),"$(FAT_NPKG)",)

clean:
	rm -f demo
