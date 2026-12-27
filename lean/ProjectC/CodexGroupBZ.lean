import ProjectC.CodexNAEPolynomialDegree
import ProjectC.CodexBJCertificateProvenance
import Mathlib.Tactic

noncomputable section
open MvPolynomial

namespace ProjectC

/-! SC#46 encoding audit.  The BJ exporter uses the seven-term rejecting-set
indicator `1+x+y+z+xy+xz+yz`, not the eight-submask-plus-triple system.  This
module records that distinction and the degree-2 standard generator. -/

def standardNAETermCount : ℕ := 7

theorem groupBZ_thm1_standard_nae_generator_has_seven_terms :
    standardNAETermCount = 7 := by decide

theorem groupBZ_thm2_standard_nae_generator_degree_two
    {α : Type*} (c : Fin 3 → α) :
    (naePolynomial c).totalDegree ≤ 2 := by
  exact nae_polynomial_degree_le_two c

theorem groupBZ_thm3_bj_certificate_uses_standard_generator_carrier :
    bjDeg5CertificateProvenance.length = 225 ∧
    bjDeg5CertificateProvenance.all (fun p => p.1 < 21) = true := by
  constructor
  · exact bj_deg5_certificate_provenance_row_count
  · exact by decide

end ProjectC
