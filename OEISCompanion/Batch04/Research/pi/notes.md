# A011545 · Dos preguntas sobre los prefijos decimales de π

El [archivo original](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/11545.lean) y [OEIS A011545](https://oeis.org/A011545) plantean dos afirmaciones universales. Para $m=10^n$, $x_n=mπ$ y $a_n=⌊x_n⌋$, Haken pregunta si $a_n$ nunca es cuadrado. La segunda pregunta, asociada a las colisiones de Galperin, pide que el intervalo abierto $(x_n,π/\arctan(1/m))$ siempre esté libre de enteros. Ambas quedan abiertas en este trabajo.

## Resultado parcial conjunto

En cada clase de paridad hay **infinitos índices que cumplen simultáneamente las dos condiciones**. La formulación de `simultaneous` en `../../OEIS.lean` da, para cada $N≥3$, un índice $N+2i$ con ambas propiedades.

1. Por la irracionalidad de π, $0<x_n-a_n<1$. La desigualdad $\sin t<t$ para $t=\arctan(1/m)>0$ y $\sqrt{1+u}≤1+u/2$ para $u≥0$ dan
   $$\frac{π}{\arctan(1/m)}<πm\sqrt{1+m^{-2}}≤πm+\frac{π}{2m}<x_n+\frac2m.$$
2. Si falla la condición de Galperin y $n≥3$, entonces $0<a_n+1-x_n<2/m<1/100$. Al multiplicar por 100 se obtiene $a_{n+2}=100(a_n+1)-1$. Es congruente con 3 módulo 4, así que no es cuadrado.
3. Si $a_n=s^2$ y $a_{n+2}$ también es cuadrado, este último está en $[100s^2,100s^2+99]$. Como $s≥10$, el siguiente cuadrado $(10s+1)^2$ queda fuera. Por tanto $a_{n+2}=100a_n$.
4. Supongamos que ningún índice $N+2i$ cumple ambas condiciones. Si hay un fallo de Galperin, el paso 2 obliga a otro fallo dos posiciones después y así indefinidamente. La distancia al entero superior se multiplica por 100 en cada paso. Si no hay fallos de Galperin, todos los prefijos de la progresión son cuadrados y el paso 3 multiplica por 100 la distancia al entero inferior. Ambas posibilidades contradicen que la distancia permanezca entre 0 y 1.

## Artículos y límite de la reducción

[The dynamics of digits](https://arxiv.org/abs/1712.06698) estudia la dinámica del billar. La [discusión en MathOverflow](https://mathoverflow.net/questions/264572/pi-in-collisions) distingue la identidad física del control de los dígitos decimales. El preprint de Yin-Kai Yu [The base-b irrationality exponent of π is one](https://arxiv.org/abs/2612.06532), fechado el 3 de diciembre de 2026, anuncia que, fijados $b≥2$ y $ε>0$, para todo $n$ suficientemente grande y todo $k∈ℤ$ se cumple $|π-k/b^n|>b^{-(1+ε)n}$.

Para $b=10$ y $ε=1/2$ la desigualdad equivale a $(k-x_n)^2m>1$. El lema condicional `no_bad_of_separated` excluye con esa hipótesis un fallo de Galperin en cualquier $n≥1$, pues un testigo daría $(k-x_n)^2m<4/m<1$. El resultado anunciado implicaría a lo sumo un conjunto finito de excepciones. No hemos validado de forma independiente la demostración del preprint ni obtenido un umbral que conecte esa estimación con el cálculo finito. La demostración de `simultaneous` es independiente del preprint. La pregunta de Haken restringe los numeradores a cuadrados y exige controlar errores de orden $1/m$, fuera del alcance de esa estimación.

## Comprobación independiente en Python

Ejecutar `python3 Batch04/Research/pi/check.py` desde la raíz del proyecto o `python3 Research/pi/check.py` desde el lote. En Python 3.9 o posterior solo requiere la biblioteca estándar.

Se comprobaron los **50 001 índices de 0 a 50 000**, incluidos ambos extremos. Todos los prefijos se descartaron mediante residuos cuadráticos en una lista de 25 módulos. En todos los índices se excluyó un entero en el intervalo. El cálculo usa enteros y es independiente de la verificación del kernel de Lean.

- La identidad de Machin $π=16\arctan(1/5)-4\arctan(1/239)$ permite acotar π por ambos lados. Con una escala de $10^{50050}$, cada sumando de la serie alternada se redondea hacia cero con error menor que una unidad. Cuando el primer término omitido es menor que una unidad, también lo es el resto. Tras descontar 30 cifras de guarda, las dos cotas producen exactamente el mismo prefijo.
- Para $n=0$ el intervalo es $(π,4)$. Para $n=1$, $10π$ tiene parte fraccionaria menor que $0.5$. Para $n≥2$ se cuentan los nueves consecutivos que siguen al prefijo, hasta la primera cifra distinta. Si hay $r$ nueves, la distancia al entero superior excede $10^{-r-1}$. En cada caso se certificó $r+2≤n$, suficiente por la cota del paso 1. La racha máxima fue 6.
- SHA-256 de las primeras 50 001 cifras, con el 3 inicial y sin punto ni salto de línea, `c330a1682b2ecb5907a1e4819b49b9a920223b3318c4dab73243d0afe2cc2ac1`.
