# A024356 · Leading Hankel determinants of the primes

Research date 2026-12-12. [OEIS A024356](https://oeis.org/A024356) records Jon Perry's conjecture of 22 March 2004 and links a table through order 200. The [upstream question](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/24356.lean) uses zero-based primes \(p_0=2,p_1=3,\ldots\). Write

$$D_n(s)=\det(s_{i+j})_{0\le i,j<n},\qquad a(n)=D_n(p),\qquad a(0)=1.$$

**Status.** The equivalence \(a(n)=0\iff n=4\) remains unresolved in this project. The Lean result gives nonzero determinants at unbounded orders, with extra information about their prime divisors. A separate exact computer calculation rules out any second zero through order 100,000. See the package logs for the Lean checks.

## A congruence at a later order

For each \(B\ge0\) there is an order \(k>B\) for which \(p_B\nmid a(k)\). In particular infinitely many orders have nonzero determinants. The prime varies with the bound. The argument allows arbitrarily many intervening singular orders.

### From a last nonsingular block to a recurrence

Work over any field, with any sequence \(s\). Write \(H_n=(s_{i+j})_{i,j<n}\). Suppose \(H_n\) is the last nonsingular block. Such an order would exist if the nonzero determinants were bounded, because the empty determinant is one. Take a nonzero kernel vector \(v\) of \(H_{n+1}\), and put

$$R_i=\sum_{j=0}^n s_{i+j}v_j.$$

The first \(n+1\) residuals vanish. Suppose \(m\) is the first index where \(R_m\ne0\). We claim \(H_{m+1}\) is nonsingular. Otherwise take a nonzero kernel vector \(w\) of this matrix, and let \(u\) be the greatest index with \(w_u\ne0\). We must have \(u\ge n\), since otherwise restricting to the first \(n\) coordinates would give a nonzero kernel vector of \(H_n\). Set \(t=m-u\). Then

$$
0=\sum_{i=0}^n v_i (H_{m+1}w)_{t+i}
 =\sum_{j=0}^m R_{t+j}w_j
 =R_mw_u\ne 0.
$$

All the rows used exist since \(t+n\le m\). The last equality uses minimality of \(m\) to the left of \(u\) and maximality of \(u\) to its right. Thus a first failure would force a later nonsingular block. It follows that \(R_i=0\) for every \(i\). These are the arguments of `first_failure` and `recurrence_of_last`.

For background, Byszewski, Graff and Ward, [Dold sequences, periodic points, and dynamics](https://arxiv.org/pdf/2007.04031#page=26), Lemma 5.5, state Kronecker's rationality criterion and prove the direction starting from rationality. The argument above proves the direction needed here directly, including the bound on the recurrence width.

### A last zero over a finite field

Assume now that the field is finite and \(s_B=0\) while all \(s_i\) with \(i>B\) are nonzero. Suppose all determinants past order \(B\) vanish. Then the preceding argument gives an order \(n\le B\) with a nontrivial relation of width \(n+1\). Let \(t\) be the first nonzero coefficient of that relation.

By the pigeonhole principle two blocks of length \(n+1\) beginning at \(a\) and \(a+d\), with \(a>B\) and \(d>0\), agree. Choose the largest \(j<a\) such that \(s_j\ne s_{j+d}\). The index \(B\) qualifies, so \(j\ge B\ge n\). By maximality and agreement of the two blocks, \(s_i=s_{i+d}\) for \(j<i\le j+n\). Subtract the two relations beginning at \(j-t\) and \(j-t+d\). The only surviving term is \(v_t(s_j-s_{j+d})\), a contradiction. This proves `isolated_zero` and `later_unit`.

Finally take \(s_i=p_i\bmod p_B\). Distinct primes are coprime, so the unique zero occurs at \(B\). Reduction modulo \(p_B\) commutes with the determinant. This gives `later_nonzero_mod` and `infinitely_many_nonzero`.

## Exact finite computation outside Lean

Run `python3 check.py` with NumPy and SymPy (tested with 2.3.5 and 1.14.0). It takes quadratic time and linear working memory. The script computes integer determinants for orders 0 through 22 by fraction-free elimination and checks the order-4 kernel vector \((6,-3,-2,1)\). It also runs the following calculation over \(\mathbb F_q\) for the trial-division-verified prime \(q=10\,000\,019\).

Define the functional \(L(X^i)=p_i\bmod q\). If \(D_n\ne0\) in this field, there is a unique monic polynomial \(P_n\) of degree \(n\) with \(L(X^iP_n)=0\) for \(0\le i<n\), by solving a system with matrix \(H_n\). In \(H_{n+1}\) replace the last column by the linear combination given by \(P_n\). The leading coefficient is one, so the determinant is unchanged. Expanding down that column gives

$$h_n=L(X^n P_n),\qquad D_{n+1}=D_n h_n.$$

The algorithm solves directly for \(P_5,P_6\) to restart beyond the known singular block. For \(n\ge6\), once \(h_n\ne0\) is checked, use

$$
\begin{aligned}
\alpha_n&=L(X^{n+1}P_n)/h_n+[X^{n-1}]P_n,\\
\beta_n&=h_n/h_{n-1},\\
P_{n+1}&=(X-\alpha_n)P_n-\beta_n P_{n-1}.
\end{aligned}
$$

Indeed the right hand side is monic and pairs to zero against \(1,X,\ldots,X^{n-2}\) by the preceding orthogonality conditions. Pairing against \(X^{n-1}\) gives zero by the choice of \(\beta_n\). Pairing against \(X^n\) gives zero by the choice of \(\alpha_n\), since \(0=L(P_nP_{n-1})=L(X^n P_{n-1})+([X^{n-1}]P_n)h_{n-1}\). The induction only divides by previously checked units. For comparison, Barry's [An orthogonal polynomial coefficient formula for the Hankel transform](https://arxiv.org/pdf/1103.5948) assumes regularity throughout. The local proof here accommodates the singular order 4.

The prime sieve ends at \(p_{199998}=2\,750\,131\). Coefficients are reduced to \([0,q-1]\) before each step. Every dot product is bounded by \(100000(q-1)p_{199998}<2^{63}\) and coefficient updates in absolute value by \(2q^2<2^{63}\). All larger scalar arithmetic uses Python integers. The residues through order 22 agree with direct elimination.

The check found that the only vanishing residue in \([0,100000]\) is at 4, with \(a(100000)\equiv9712190\pmod q\). Every nonzero residue implies a nonzero integer determinant. The SHA-256 of the 100,001 residues in order, each a little-endian unsigned 32-bit word, is `e1b3f02bc2e44df69188d3bc06b08f8cceac64bf440126abbd238aa1b9c0457e`. The digest serves to compare runs. The independent script and derivation establish the finite check.

Any new zero would have order at least 100,001. To settle uniqueness one still needs to rule out *each* such order, including an isolated failure followed by nonsingular orders.
