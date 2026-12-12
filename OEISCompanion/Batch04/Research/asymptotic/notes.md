# A034693 · Dos conjeturas sobre el orden de crecimiento

Para \(n\ge 1\) escribimos \(a(n)=\min\{k\ge 1:nk+1\ \text{es primo}\}\). La [entrada A034693 de OEIS](https://oeis.org/A034693) atribuye la cota superior a Thomas Ordowski (2014) y la conjetura opuesta a Charles R. Greathouse IV (2016).

## Resultado matemático

Para cualquier \(C\in\mathbb R\) y cualquier \(N\) existe un entero \(n\ge N\) tal que

\[
  a(n)>C\log n\log\log n.
\]

Esto demuestra la conjetura de Greathouse y refuta la de Ordowski. La prueba se basa en dos resultados intermedios de la formalización de OpenAI sobre intervalos sin primos. La adaptación esencial consiste en cambiar los residuos de la criba para la familia multiplicativa \(nk+1\). La verificación de la compilación del lote se registra por separado.

## Argumento

En adelante \(\log_j\) denota el logaritmo natural iterado \(j\) veces. Sean \(x\) real suficientemente grande y \(Q=\prod_{p\le x} p\). Utilizamos los resultados siguientes de [OpenAI, *Improved Long Gaps Between Primes*, §§3–4](https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf) en su [formulación en Lean a la revisión 03a1190](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean). La licencia es Apache 2.0.

1. **Cobertura parcial.** Existen constantes \(\eta,\delta>0\) tales que para
   \[
      H=\left\lfloor \eta \frac{x(\log x)^2\log_3 x}{(\log_2 x)^2}\right\rfloor,
      \qquad x<H\le x(\log x)^2,
   \]
   se pueden elegir residuos \(c_p\bmod p\), uno para cada primo \(p\le x\), de modo que a lo sumo \(\delta x\) enteros del intervalo \([1,H]\) eviten todos esos residuos. Se usan los lemas [eventually_covering_residues](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L4286) y [eventually_coverLength_bounds](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L4229).
2. **Raíces simultáneas.** Sea \(S\) un conjunto no vacío de tamaño a lo sumo \(\delta x\). Para cada primo auxiliar \(p\) de la criba, asígnese inyectivamente a cada \(k\in S\) una clase \(\rho_p(k)\bmod p\). Existe \(0\le u<\lfloor e^x\rfloor\) tal que, para cada \(k\in S\), algún primo auxiliar cumple \(u\equiv\rho_p(k)\pmod p\). Todos los auxiliares satisfacen \(H<p<Q\). Esto combina [eventually_simultaneous_roots](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L3480), [eventually_sieveY_lt_primorial](https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L3544) y la cota inferior del corte auxiliar. La libertad de asignar clases inyectivas es lo que permite la nueva aplicación.

**Primera etapa.** Por el teorema chino del resto, tomamos \(B\ge Q\) tal que \(B\equiv-c_p\pmod p\) para todo \(p\le x\). Puede ocurrir que \(B\) carezca de inverso módulo \(Q\). Elegimos
\[
  r=\max\{j\le B:\gcd(j,Q)=1\}.
\]
Este máximo existe porque \(1\) pertenece al conjunto. Si \(1\le k\le H\) y \(\gcd(r+k,Q)=1\), entonces \(r+k>B\) por la maximalidad de \(r\). Así, \(s=r+k-B\) satisface \(1\le s\le H\) y evita todos los residuos \(c_p\), pues \(B+s=r+k\). La aplicación \(k\mapsto s\) es inyectiva. Se deduce que
\[
 S=\{1\le k\le H:\gcd(r+k,Q)=1\},\qquad |S|\le\delta x.
\]
Este desplazamiento al coprimo precedente preserva la longitud completa de la cobertura y admite residuos iniciales nulos.

**Segunda etapa.** Sea \(0\le b<Q\) el inverso de \(r\) módulo \(Q\). Buscamos \(n=b+Q(u+1)\). Si \(k\notin S\) pertenece a \([1,H]\), algún primo \(p\mid Q\) divide \(r+k\). Por tanto \(p\mid n(r+k)\equiv nk+1\pmod Q\), y \(p\le Q\le n<nk+1\).

Para \(k\in S\) y cada primo auxiliar \(p\), elegimos en \(\mathbb F_p\)
\[
  \rho_p(k)=-\frac{b+Q+k^{-1}}{Q}.
\]
Se cumple \(p>x\), luego \(p\nmid Q\). También \(1\le k\le H<p\). Los inversos existen y las raíces son distintas para distintos \(k\), por la inyectividad de la inversión en las unidades de \(\mathbb F_p\). El resultado de raíces simultáneas da un solo \(u\) para el que cada \(k\in S\) tiene un divisor \(p\mid nk+1\), pues \(b+Q(u+1)\equiv-k^{-1}\pmod p\). Este divisor es propio porque \(p<Q\le n<nk+1\). Si \(S\) está vacío basta \(u=0\). Hemos probado \(a(n)>H\).

**Comparación de tamaños.** La estimación elemental \(Q\le4^{\lfloor x\rfloor}\) da
\[
  Q\le n<Q(1+e^x)\le e^{8x}.
\]
Así \(n\to\infty\) ya que \(Q\ge\lfloor x\rfloor\). Para \(x\) grande se cumple \(\log n\log_2 n\le16x\log x\). Por otro lado, \((\log_2 x)^2\le\log x\) para \(x\) grande. Al absorber el redondeo en \(\eta/2\) resulta
\[
  H \ge \frac{\eta}{2}x\log x\,\log_3 x.
\]
El cociente \(a(n)/(\log n\log_2 n)\) supera \(\eta\log_3 x/32\), que tiende a infinito. La división real totalizada en Lean en \(n=0,1\) y el signo del denominador en \(n=2\) carecen de efecto sobre el resultado. Para los índices suficientemente grandes el denominador es positivo.

## Qué demuestra cada parte

- La demostración elemental en Lean da la equivalencia entre las dos afirmaciones tras negar una de ellas, la transferencia general de intervalos sin coprimos y \(a(y\#+1)\ge y\). Esta última desigualdad proporciona por sí sola una subsucesión con \(a(n)\ge\log n/\log 4\).
- La nueva parte en Lean usa las raíces recíprocas, desplaza el origen hasta una unidad y obtiene la estimación de tamaño en el teorema *eventually_high_a*. El paso analítico final compara la longitud obtenida con la escala de Ordowski. La declaración del resultado de intervalos entre primos por sí sola no implica esta conclusión. Se necesitan los dos lemas intermedios indicados.
- El programa [check.py](check.py) prueba 1300 configuraciones pequeñas con semilla fija. La modificación del origen fue necesaria en 1043 casos y redujo estrictamente el número de supervivientes en 510. Para comprobar divisibilidad, el programa asigna un primo auxiliar por superviviente y usa el teorema chino del resto. Esta comprobación finita no aporta la cota \(u<e^x\), que procede del lema de raíces simultáneas.

## Comparación con otros resultados

La [ecuación (1.2) de Ford, Green, Konyagin, Maynard y Tao](https://arxiv.org/pdf/1412.5029) da para la cobertura completa por los primos hasta \(x\) una cota inferior proporcional a \(x\log x\,\log_3 x/\log_2 x\). El factor \(\log_3 x/\log_2 x\) tiende a cero, así que ese resultado junto con la transferencia elemental no alcanza la escala necesaria. Por otra parte, [Li, Pratt y Shakan](https://arxiv.org/abs/1607.02543) consideran el máximo del menor primo sobre clases reducidas. Aquí la clase queda fijada en \(1\bmod n\). Las fuentes consultadas no permiten atribuir prioridad a esta adaptación.

[1] [Yi Yu (2026), *A Simultaneous Lower Bound Toward Greathouse's Conjecture Holds Along Finite Polynomial Families*](https://consensus.app/papers/yu-a-simultaneous-lower-bound-toward-greathouses/w:74dc978f-3ef6-48f3-af0d-e41af8a9d597/). Según el resumen de este manuscrito de Zenodo sin revisión por pares, para familias polinómicas finitas se consigue simultáneamente la escala de Greathouse multiplicada por \(\log_4 n/(\log_3 n)^2\), con una constante dependiente de la familia. El factor tiende a cero. En esta nota se estudia una sola sucesión, sin exigir simultaneidad para varias familias.
