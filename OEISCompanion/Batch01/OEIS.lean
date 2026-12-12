import OEIS.Fidelity
import OEIS.MurthyAudit
import OEIS.PrimePower
import OEIS.Growth
import OEIS.Statements

namespace BatchCheck

theorem firstIndex : BatchSpec.firstIndex := Murthy.prescribe_first

theorem corrected : BatchSpec.corrected := OeisA87207.hits_zero_iff_prime_power

#print axioms firstIndex
#print axioms corrected

end BatchCheck
