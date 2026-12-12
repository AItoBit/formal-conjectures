module

import FormalConjectures.OEIS.«2»
import FormalConjectures.OEIS.«40»
import FormalConjectures.OEIS.«41»
import FormalConjectures.OEIS.«224»
import FormalConjectures.OEIS.«945»
import FormalConjectures.OEIS.«1146»
import FormalConjectures.OEIS.«1157»
import FormalConjectures.OEIS.«1599»
import FormalConjectures.OEIS.«2326»
import FormalConjectures.OEIS.«2407»

/-! # Check the types and proof dependencies of the proposed OEIS additions -/

#check OeisA2.cursor_eq_a
#print axioms OeisA2.cursor_eq_a
#check OeisA2.prefix_length_add_count
#print axioms OeisA2.prefix_length_add_count
#check OeisA2.density_one_iff_prefix_growth
#print axioms OeisA2.density_one_iff_prefix_growth
#check OeisA40.exists_gt_log_log_sub_lt
#print axioms OeisA40.exists_gt_log_log_sub_lt
#check OeisA41.card_parts
#print axioms OeisA41.card_parts
#check OeisA41.partitionNumber_3
#print axioms OeisA41.partitionNumber_3
#check OeisA41.partitionNumber_4
#print axioms OeisA41.partitionNumber_4
#check OeisA41.partitionNumber_5
#print axioms OeisA41.partitionNumber_5
#check OeisA41.no_power_iff_prime_exponents
#print axioms OeisA41.no_power_iff_prime_exponents
#check OeisA41.no_power_of_le_five
#print axioms OeisA41.no_power_of_le_five
#check OeisA224.a_eq_card_image
#print axioms OeisA224.a_eq_card_image
#check OeisA224.a_le_half_of_not_prime
#print axioms OeisA224.a_le_half_of_not_prime
#check OeisA224.exists_quotient_gt_four
#print axioms OeisA224.exists_quotient_gt_four
#check OeisA945.prime_a_succ
#print axioms OeisA945.prime_a_succ
#check OeisA945.prime_dvd_b_iff
#print axioms OeisA945.prime_dvd_b_iff
#check OeisA945.injective_a_succ
#print axioms OeisA945.injective_a_succ
#check OeisA1146.four_dvd_of_divisibility
#print axioms OeisA1146.four_dvd_of_divisibility
#check OeisA1146.conjecture_of_isPrimePow
#print axioms OeisA1146.conjecture_of_isPrimePow
#check OeisA1157.sigma_div_pow_eq_sum
#print axioms OeisA1157.sigma_div_pow_eq_sum
#check OeisA1157.floor_sigma_div_pow
#print axioms OeisA1157.floor_sigma_div_pow
#check OeisA1157.fract_sigma_div_pow_eq_iff
#print axioms OeisA1157.fract_sigma_div_pow_eq_iff
#check OeisA1157.fract_ne_of_coprime
#print axioms OeisA1157.fract_ne_of_coprime
#check OeisA1157.fract_ne_prime_pow
#print axioms OeisA1157.fract_ne_prime_pow
#check OeisA1157.fract_ne_of_coprime_indices
#print axioms OeisA1157.fract_ne_of_coprime_indices
#check OeisA1157.fract_ne_of_squarefree
#print axioms OeisA1157.fract_ne_of_squarefree
#check OeisA1599.not_coprime_sigma_one
#print axioms OeisA1599.not_coprime_sigma_one
#check OeisA1599.not_a_of_isPrimePow
#print axioms OeisA1599.not_a_of_isPrimePow
#check OeisA2326.a_prime_pow
#print axioms OeisA2326.a_prime_pow
#check OeisA2326.a_prime_pow_succ_iff
#print axioms OeisA2326.a_prime_pow_succ_iff
#check OeisA2326.conjecture1_iff_forall
#print axioms OeisA2326.conjecture1_iff_forall
#check OeisA2326.a_prime_pow_succ_of_lt_10000
#print axioms OeisA2326.a_prime_pow_succ_of_lt_10000
#check OeisA2407.a_iff_quadratic
#print axioms OeisA2407.a_iff_quadratic
#check OeisA2407.a_iff_square
#print axioms OeisA2407.a_iff_square
#check OeisA2407.infinite_iff_quadratic
#print axioms OeisA2407.infinite_iff_quadratic

#print axioms OeisA2.density_one
#print axioms OeisA40.conjecture
#print axioms OeisA41.noPowerPartitionNumber
#print axioms OeisA224.conjecture
#print axioms OeisA945.every_prime_occurs
#print axioms OeisA1146.conjecture
#print axioms OeisA1157.conjecture
#print axioms OeisA1599.eq_one_of_odd_of_a
#print axioms OeisA2326.conjecture1
#print axioms OeisA2326.conjecture2
#print axioms OeisA2407.conjecture
