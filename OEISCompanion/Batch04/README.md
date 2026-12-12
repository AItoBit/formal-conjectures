# Plan OEIS · Lote 04

**12 de diciembre de 2026** · Se han revisado diez enunciados de seis sucesiones. Una demostración responde a dos de ellos. Los ocho restantes tienen resultados parciales.

## A034693

Sea $a(n)$ el menor multiplicador natural $k$ para el cual $nk+1$ es primo. Para cada constante real $C$ y cada $N$ se obtiene algún $n\ge N$ tal que

$$a(n) > C\log n\,\log\log n.$$

El cociente es ilimitado por arriba. Esto demuestra la contra-conjetura de Greathouse y refuta la cota de Ordowski. Ambas figuran en [A034693](https://oeis.org/A034693). Tampoco se puede afirmar que el cociente tienda a infinito. El lema `prescribed_multiple` da valores arbitrariamente grandes del índice para los que el multiplicador mínimo vale uno.

La [demostración en español](Research/asymptotic/notes.md) y la [versión en inglés](Research/asymptotic/Proof.md) explican la adaptación del argumento de [OpenAI](https://github.com/openai/LongGapsBetweenPrimes/tree/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b). Una cobertura por primos pequeños deja pocos multiplicadores sin cubrir. Para estos se eligen raíces recíprocas distintas módulo cada primo auxiliar. El lema de raíces simultáneas permite elegir un solo índice que descarta todos los multiplicadores pequeños. La cota de tamaño de ese índice da el crecimiento requerido. La demostración se refiere a la definición indicada y no pretende establecer prioridad bibliográfica.

## Los diez enunciados

| Enunciado y notas | Resultado | Alcance o trabajo pendiente |
|---|---|---|
| [A011545 · conjecture1](Research/pi/notes.md) | En cada paridad hay infinitos índices en los que el prefijo de π no es cuadrado y el intervalo de Galperin no contiene enteros. Si dos prefijos cuadrados están separados por dos cifras, las cifras añadidas son 00 para n ≥ 3. | Excluir también los cuadrados aislados. El cálculo independiente hasta n = 50.000 no controla la cola. |
| [A011545 · conjecture2](Research/pi/notes.md) | Un fallo para n ≥ 3 exige una aproximación a un entero por debajo y las dos cifras siguientes son 99. Se da un criterio suficiente de separación y se comprueban por cálculo los índices de 0 a 50.000. | Obtener una cota efectiva que enlace los casos finitos con la estimación asintótica de la literatura. |
| [A017666 · conjecture](Research/practical/notes.md) | Se reproduce la equivalencia de LainsNL con la inexistencia de números multiperfectos impares mayores que uno. Se prueba la implicación cuando el mcd es libre de cuadrados y también bajo una cota cúbica para su parte impar. | Descartar los posibles factores multiperfectos impares que escapan a los criterios suficientes. |
| [A024356 · conjecture](Research/hankel/notes.md) | El determinante vale cero en el orden 4. Para todo B hay un orden k > B cuyo determinante no es divisible por el primo de índice B. El cálculo modular hasta 100.000 solo detecta el cero de orden 4. | Descartar otros ceros aislados a partir del orden 100.001 y certificar en Lean la parte finita si se usa para cerrar la conjetura. |
| [A034693 · a_isBigO](Research/asymptotic/notes.md) | Se refuta la cota a(n) = O(log n log log n). La cobertura por primos pequeños y una criba de raíces simultáneas dan valores por encima de cualquier constante multiplicativa. | Se refuta la formulación de Ordowski. La negación no da un contraejemplo a las cotas puntuales de Murthy y Pe. |
| [A034693 · a_unbounded](Research/asymptotic/notes.md) | Se demuestra la contra-conjetura de Greathouse. Para todo C y N hay un índice n ≥ N con a(n) > C log n log log n. La adaptación de la criba usa las raíces recíprocas de los multiplicadores. | Se obtiene falta de cota superior. El cociente no tiene por qué tender a infinito a lo largo de todos los índices. |
| [A034693 · exists_k](Research/least/notes.md) | Para cualesquiera m, q positivos hay infinitos múltiplos n de q con multiplicador mínimo igual a m. Se pueden cumplir simultáneamente las dos cotas para k y la cota para el primo. | Cubrir todos los módulos n > 1. La existencia de familias infinitas no implica uniformidad. |
| [A034693 · exists_k_stronger](Research/least/notes.md) | La cota con raíz cuarta equivale exactamente a (a(n) − 1)⁴ < n³ para n positivo e implica la cota débil. Se verifica para familias infinitas y se comprueba por cálculo hasta dos millones. | Demostrar la desigualdad entera para todo n positivo o encontrar un contraejemplo. |
| [A034694 · conjecture](Research/least/notes.md) | Para n positivo, A034694(n) = n·A034693(n) + 1. Si n > 1, la cota cuadrática equivale punto por punto a la existencia de k < n con nk + 1 primo. La PR #10270 aporta esta relación al repositorio. | Resolver el enunciado equivalente de A034693 para cada n > 1. |
| [A037274 · home_prime_conjecture](Research/home/notes.md) | Para un compuesto n, el incremento al concatenar los factores primos cumple (S(n) − n)² ≥ 12n. Si tras k pasos el valor sigue siendo compuesto, es al menos n + 2k(k + 2). | Probar que toda órbita con inicio n ≥ 2 desciende en algún paso por debajo de esa barrera, o construir una órbita que nunca lo haga. |

## Verificación

- `OEIS.lean` contiene las diez preguntas como proposiciones y 71 teoremas y lemas, incluidos auxiliares, resultados de la literatura y adaptaciones. Las definiciones de tipo Prop no cuentan como pruebas.
- `LongGapsBetweenPrimes.lean` contiene la demostración auxiliar de OpenAI. Se conserva el texto matemático y solo se sustituye la importación global de Mathlib por una lista de módulos. Las revisiones, licencias y huellas se indican en [NOTICE](NOTICE) y [status.json](Verification/status.json).
- `Greathouse.lean` aporta nueve declaraciones. Las finales son `OeisA34693.a_unbounded` y `OeisA34693.not_a_isBigO`. Sus tipos son el segundo enunciado y la negación del primero. Las 80 declaraciones auditadas del lote solo dependen de `propext`, `Classical.choice` y `Quot.sound`. La auditoría incluye los lemas privados. Las declaraciones del archivo de OpenAI se contabilizan aparte.
- [Correspondencia de tipos](Verification/questions.md), [objetos Git](Verification/upstream.log), [inventario](Research/claims.json) y [comprobaciones numéricas](Verification/computations.log). Los programas son pruebas finitas independientes. En A037274 el argumento de conteo más fuerte de las notas solo está desarrollado en papel.

## Cómo reproducirlo

Desde el directorio que contiene este archivo, con elan, Bash y Python 3.12. La primera compilación necesita descargar la versión fijada de Lean y las dependencias de Mathlib.

```bash
bash verify.sh
python3 Verification/check.py
python3 -m pip install numpy==2.3.5 sympy==1.14.0
bash replay.sh
sha256sum -c SHA256SUMS
```

El primer comando compila en serie, trata los avisos como errores y comprueba los informes de dependencias. El segundo audita los registros incluidos sin recompilar. La última comprobación contrasta el contenido entregado con sus huellas.

## Contribución a Formal Conjectures

La [PR #10270](https://github.com/google-deepmind/formal-conjectures/pull/10270) añade tres lemas breves a A034694. Los tres controles de GitHub pasaron en la revisión `f71bdac3d43d7e4d4f80664b3bb7e48e140f44c6`, incluida la [compilación del proyecto](https://github.com/google-deepmind/formal-conjectures/actions/runs/48967310319). La prueba asintótica extensa se entrega por separado. `Verification/PR-10270.txt` es la prueba de los tres lemas con las definiciones originales y sin los atributos específicos del repositorio. [Registro de axiomas](Verification/PR-10270.log).

La búsqueda de trabajos previos se documenta en las notas y en [las consultas de PR](Research/pull-requests.json). Los resultados computacionales sobre A034693 y A034694 reproducen un rango finito. La equivalencia de A017666 con la ausencia de números multiperfectos impares es de LainsNL.
