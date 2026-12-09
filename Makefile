# The proof trimmer (tools/qlrup-trim.cc): plain C++, no part of the verified
# checker.  The checker itself is built with 'lake build'.
CXX ?= c++
CXXFLAGS ?= -std=c++20 -O2 -Wall -Wextra
BIN := .lake/build/bin

all: $(BIN)/qlrup-trim

$(BIN)/qlrup-trim: tools/qlrup-trim.cc
	mkdir -p $(BIN)
	$(CXX) $(CXXFLAGS) -o $@ $<

clean:
	rm -f $(BIN)/qlrup-trim

.PHONY: all clean
