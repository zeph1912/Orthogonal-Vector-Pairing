PYTHON ?= python3
LEAN ?= lean
export LEAN
.PHONY: check python lean symbolic hashes all table
check python lean symbolic hashes all:
	$(PYTHON) -B verify.py $@

table:
	$(PYTHON) -B print_table.py
