module

public import Concordia.Organs
public import Concordia.HenselFinite

namespace Concordia

/-- The complete five-organ arithmetic body. -/
public theorem concordia :
    CRTClaim ∧ HenselClaim ∧ CyclicClaim ∧ EulerClaim ∧ ReciprocityClaim :=
  ⟨crt_organ, hensel_organ, cyclic_organ, euler_organ, reciprocity_organ⟩

end Concordia

