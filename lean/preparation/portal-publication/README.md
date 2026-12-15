# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sorting-class size of the stack avoiding 1-23 and 13-2

## Original statement

    Let $\operatorname{Sort}_n(\mathrm{SC}_{1\underline{23},\,\underline{13}2})$ be the set of permutations in $S_n$ sorted to the identity by $s\circ\mathrm{SC}_{1\underline{23},\,\underline{13}2}$, where $s$ is West’s stack-sorting map. Equivalently, these are the inputs whose output from $\mathrm{SC}_{1\underline{23},\,\underline{13}2}$ avoids the classical pattern $231$. Prove or disprove Zhao’s conjecture that for every positive integer $n$,
    
    $$
    \bigl|\operatorname{Sort}_n(\mathrm{SC}_{1\underline{23},\,\underline{13}2})\bigr|
    =(n-1)2^{n-2}+1.
    $$
    
    The first term, at $n=1$, is $1$. Table 4 associates this enumeration with OEIS A005183.

## Source or original work

    William Zhao, Stack-Sorting with Stacks Avoiding Vincular Patterns, arXiv:2410.17057v1 (19 October 2024), Section 5, Table 4, A005183 row and the conjecture sentence after the table, p. 21.

## Definitions and assumptions

    $S_n$ consists of the permutations of $1,\ldots,n$, with $n\ge 1$. The stack is read from top to bottom. A subsequence with the relative order $123$ realizes $1\underline{23}$ when its second and third positions are adjacent. A subsequence with the relative order $132$ realizes $\underline{13}2$ when its first and second positions are adjacent.
    
    The map $\mathrm{SC}_{1\underline{23},\,\underline{13}2}$ uses a single stack in a right-greedy manner. Read the input in order and push the next entry when the resulting stack avoids both patterns. Otherwise, pop the top entry to the output and retry the same input entry. When the input is exhausted, pop the remaining entries to the output.
