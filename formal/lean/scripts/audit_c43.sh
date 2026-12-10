#!/bin/sh
# Grep audits for Model-C4.3 (C-4.3 §4.0 part A rows C-1.1-ORD, C-2.4-READ,
# C-0-ADM). Run from formal/lean. Prints each audit's hits; an audit passes when
# every hit is in an allowed place (listed after it).
D=Quintessence/C43
echo "== no-ident-order (C-1.1-ORD): order/sort on Ident-role values in Core/Logic/L0 =="
grep -n "mergeSort\|List.sort\|insertionSort" $D/Core.lean $D/Logic.lean $D/L0.lean
grep -n "\bmin\b\|\bmax\b" $D/Core.lean $D/Logic.lean $D/L0.lean
echo "  allowed: cmpC/stageSum/costE (Nat cell counts), numBound/cntAr (Nat), ltV (Int/Str/Num values only)"
echo "== defining-readers (C-2.4-READ): matches on Fact.rel/op/guard/grant over fact lists in Core =="
grep -n "| \.rel \|| \.op \|| \.guard \|| \.grant " $D/Core.lean
echo "  allowed: relOf/opOf/guardOf/grantOf, Fact.* accessors, trig, applyOp .revoke, guardUnder"
echo "== no-alloc-in-logic: Alloc not read by Logic/L0 =="
grep -n "alloc" $D/Logic.lean $D/L0.lean $D/LogicInv.lean
echo "== adm-only: freshness test is applied only through admissible / admissibleM =="
grep -n "fresh " $D/Core.lean
