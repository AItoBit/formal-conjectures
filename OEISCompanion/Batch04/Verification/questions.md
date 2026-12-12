# Correspondencia de los diez enunciados

Los parámetros se cuantifican universalmente y las hipótesis se expresan mediante implicaciones. Cada definición de tipo Prop identifica una pregunta. Su presencia en el proyecto no cuenta como prueba. La tabla de resultados de README.md identifica qué teoremas se consiguieron.

Las referencias remiten a la revisión del plan. Los archivos y las definiciones de apoyo se cotejaron con la base de la PR. Esta revisión textual no sustituye a una comprobación del comparador entre dos proyectos Lean.

## [OeisA11545.conjecture1](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/11545.lean#L70)

Tipo original en el objeto Git `d8b8eee5da6b4aceec1ac2364afaabdfbc3cb579`.

```lean
theorem conjecture1 : ∀ n, ¬ IsSquare (a n)
```

Proposición en el espacio de nombres `OeisA11545`.

```lean
def target1 : Prop := ∀ n, ¬ IsSquare (a n)
```

## [OeisA11545.conjecture2](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/11545.lean#L85)

Tipo original en el objeto Git `d8b8eee5da6b4aceec1ac2364afaabdfbc3cb579`.

```lean
theorem conjecture2 :
    ∀ n : ℕ, ¬ ∃ (k : ℤ),
      (Real.pi * (10 : ℝ) ^ n.cast < k.cast) ∧
      (k.cast < Real.pi / Real.arctan (1 / (10 : ℝ) ^ n.cast))
```

Proposición en el espacio de nombres `OeisA11545`.

```lean
def target2 : Prop :=
    ∀ n : ℕ, ¬ ∃ (k : ℤ),
      (Real.pi * (10 : ℝ) ^ n.cast < k.cast) ∧
      (k.cast < Real.pi / Real.arctan (1 / (10 : ℝ) ^ n.cast))
```

## [OeisA17666.conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/17666.lean#L64)

Tipo original en el objeto Git `47042735b487e9af54ce87962fb9d9ffebf778aa`.

```lean
theorem conjecture (n : ℕ) (hn : 0 < n) : OeisA5153.A (a n) → OeisA5153.A n
```

Proposición en el espacio de nombres `OeisA17666`.

```lean
def target : Prop := ∀ n : ℕ, 0 < n → OeisA5153.A (a n) → OeisA5153.A n
```

## [OeisA24356.conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/24356.lean#L85)

Tipo original en el objeto Git `31fe7af299f08756c1adca53b053b52da3878305`.

```lean
theorem conjecture : ∀ n : ℕ, a n = 0 ↔ n = 4
```

Proposición en el espacio de nombres `OeisA24356`.

```lean
def target : Prop := ∀ n : ℕ, a n = 0 ↔ n = 4
```

## [OeisA34693.a_isBigO](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/34693.lean#L96)

Tipo original en el objeto Git `e5df8b673cf332a844d52742d709e181b48b872d`.

```lean
theorem a_isBigO : (fun n ↦ (a n : ℝ)) =O[atTop] (fun n ↦ Real.log n * Real.log (Real.log n))
```

Proposición en el espacio de nombres `OeisA34693`.

```lean
def target3 : Prop :=
  (fun n ↦ (a n : ℝ)) =O[atTop] (fun n ↦ Real.log n * Real.log (Real.log n))
```

## [OeisA34693.a_unbounded](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/34693.lean#L101)

Tipo original en el objeto Git `e5df8b673cf332a844d52742d709e181b48b872d`.

```lean
theorem a_unbounded : ¬BddAbove (Set.range fun n ↦ a n / (Real.log n * Real.log (Real.log n)))
```

Proposición en el espacio de nombres `OeisA34693`.

```lean
def target4 : Prop :=
  ¬BddAbove (Set.range fun n ↦ a n / (Real.log n * Real.log (Real.log n)))
```

## [OeisA34693.exists_k](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/34693.lean#L61)

Tipo original en el objeto Git `e5df8b673cf332a844d52742d709e181b48b872d`.

```lean
theorem exists_k {n : ℕ} (hn : 1 < n) : ∃ k < n, (n * k + 1).Prime
```

Proposición en el espacio de nombres `OeisA34693`.

```lean
def target1 : Prop := ∀ {n : ℕ}, 1 < n → ∃ k < n, (n * k + 1).Prime
```

## [OeisA34693.exists_k_stronger](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/34693.lean#L67)

Tipo original en el objeto Git `e5df8b673cf332a844d52742d709e181b48b872d`.

```lean
theorem exists_k_stronger {n : ℕ} (hn : 0 < n) : ∃ k : ℕ,
    k < 1 + (Real.nthRoot 4 n) ^ 3 ∧ (n * k + 1).Prime
```

Proposición en el espacio de nombres `OeisA34693`.

```lean
def target2 : Prop := ∀ {n : ℕ}, 0 < n → ∃ k : ℕ,
    k < 1 + (Real.nthRoot 4 n) ^ 3 ∧ (n * k + 1).Prime
```

## [OeisA34694.conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/34694.lean#L59)

Tipo original en el objeto Git `074d0815d9735e4562d141fbb4e410f95b00beda`.

```lean
theorem conjecture (n : ℕ) (hn : 1 < n) : a n < n ^ 2
```

Proposición en el espacio de nombres `OeisA34694`.

```lean
def target : Prop := ∀ n : ℕ, 1 < n → a n < n ^ 2
```

## [OeisA37274.home_prime_conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/OEIS/37274.lean#L59)

Tipo original en el objeto Git `3ecb44e4cc23b296eeeea64c7110dbe4819f0a0f`.

```lean
theorem home_prime_conjecture : ∀ n : ℕ, 2 ≤ n → ReachesPrime n
```

Proposición en el espacio de nombres `OeisA37274`.

```lean
def target : Prop := ∀ n : ℕ, 2 ≤ n → ReachesPrime n
```
