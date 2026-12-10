# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling’s OEIS A289004 conjecture on Pell word rewrite lengths

## Original statement

    Let $w_0=00$. To obtain $w_{n+1}$ from $w_n$, scan the input word once from left to right using the rules below.
    $$
    00\mapsto0010,\qquad 01\mapsto001,\qquad 10\mapsto010.
    $$
    When a listed pair is encountered, write its image and consume both input symbols. At any other position, copy the current input symbol and advance by one. This retains a final unpaired symbol.
    
    Independently, define the integer sequence $a(n)$ by the initial values
    $$
    (a(0),a(1),\ldots,a(9))=(2,4,7,11,18,31,52,89,151,257).
    $$
    and by the following recurrence for each integer $n\ge 0$.
    $$
    a(n+10)=2a(n+9)-a(n+8)+2a(n+6)-a(n+5)+a(n+3)-a(n+2)-a(n).
    $$
    
    Does $\lvert w_n\rvert=a(n)$ hold for every integer $n\ge 0$?

## Source or original work

    Clark Kimberling, The On-Line Encyclopedia of Integer Sequences, A289004, COMMENTS (entry dated June 26, 2017).

## Definitions and assumptions

    The seed has index zero. The word length $\lvert w_n\rvert$ counts symbols and is viewed as an integer.
