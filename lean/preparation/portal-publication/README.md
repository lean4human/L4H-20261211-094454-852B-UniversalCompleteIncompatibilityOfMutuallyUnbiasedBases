# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dimensions where every mutually unbiased pair of bases is completely incompatible

## Original statement

    Determine all dimensions $d\ge 2$ in which every pair of mutually unbiased orthonormal bases of $\mathbb C^d$ is completely incompatible.
    
    The exact classification to verify is
    $$
    \bigl[\text{every mutually unbiased pair of orthonormal bases of }\mathbb C^d
    \text{ is completely incompatible}\bigr]
    \quad\Longleftrightarrow\quad d\in\{2,3,5\}.
    $$

## Source or original work

    Stephan De Bièvre, Relating incompatibility, noncommutativity, uncertainty and Kirkwood-Dirac nonclassicality, July 2022 preprint. Section Six, page twenty-one, second of the two questions on mutual unbiasedness and complete incompatibility.

## Definitions and assumptions

    Let $d\ge 2$ be an integer, and give $\mathbb C^d$ its usual Hermitian inner product. Two orthonormal bases $A=(a_i)_{i=1}^d$ and $B=(b_j)_{j=1}^d$ are mutually unbiased if $|\langle a_i,b_j\rangle|=1/\sqrt d$ for every $i,j\in\{1,\ldots,d\}$. They are completely incompatible if, for all $S,T\subseteq\{1,\ldots,d\}$ with $|S|+|T|\le d$,
    $$
    \operatorname{span}_{\mathbb C}\{a_i:i\in S\}\ \cap\
    \operatorname{span}_{\mathbb C}\{b_j:j\in T\}=\{0\}.
    $$
    The index subsets may be empty. The two spans are the images of the corresponding orthogonal coordinate projections.
