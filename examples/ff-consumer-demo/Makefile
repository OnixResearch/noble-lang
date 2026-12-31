CC ?= cc
CFLAGS ?= -std=c99 -O2 -Wall -Wextra -Werror

# Auto-detect unpacked consumer release bundle (../../include) vs repository checkout
INC_FLAGS := $(if $(wildcard ../../include/noble_npkg.h),-I../../include,-I../../tools/noble-pack/include -I../../tools/noble-crypto-so/include)
ABI_LIBDIR ?= ../../tools/noble-verify-abi/target/debug
NPKG ?= ../../lib/libnoble_crypto.npkg
PARSE_NPKG ?= $(if $(wildcard ../../lib/libnoble_parse.npkg),../../lib/libnoble_parse.npkg,)
FAT_NPKG ?= $(if $(wildcard ../../lib/libnoble_crypto_fat.npkg),../../lib/libnoble_crypto_fat.npkg,)

.PHONY: all run admitted-check demo-admitted clean

all: demo

demo: demo.c
	$(CC) $(CFLAGS) $(INC_FLAGS) demo.c -o demo

demo-admitted: demo.c
	$(CC) $(CFLAGS) $(INC_FLAGS) -DNOBLE_WITH_VERIFY_ABI=1 demo.c -L"$(ABI_LIBDIR)" -Wl,-rpath,"$(ABI_LIBDIR)" -lnoble_verify_abi -o demo-admitted

admitted-check: demo-admitted
	./demo-admitted --admitted-check

run: demo
	./demo "$(NPKG)" $(if $(PARSE_NPKG),"$(PARSE_NPKG)",) $(if $(FAT_NPKG),"$(FAT_NPKG)",)

clean:
	rm -f demo demo-admitted
