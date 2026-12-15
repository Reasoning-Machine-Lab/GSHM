import GSSpectral.Elementary.Reproducing
import GSSpectral.Elementary.Weights
import GSSpectral.Skeleton.Endpoint
import GSSpectral.Skeleton.CTwo
import GSSpectral.Skeleton.Correlation
import GSSpectral.Classical.Lemma21
import GSSpectral.Classical.Endpoint

/-! Axiom audit: every result below should depend only on `propext`, `Classical.choice`
and `Quot.sound`. All analytic inputs are explicit hypotheses (structure fields). -/

#print axioms GSSpectral.LPData.reproducing
#print axioms GSSpectral.LPData.sum_theta_sq_le
#print axioms GSSpectral.LPData.sum_lintegral_theta_sq_le
#print axioms GSSpectral.weight_cmp
#print axioms GSSpectral.holder_exponent
#print axioms GSSpectral.EndpointData.endpoint
#print axioms GSSpectral.C2Data.C2
#print axioms GSSpectral.CorrData.Cp_holds
#print axioms GSSpectral.CorrData.endpoint_corr
#print axioms GSSpectral.Classical.lemma21_origin
#print axioms GSSpectral.Classical.lemma21
#print axioms GSSpectral.Classical.GSData.pointwise
#print axioms GSSpectral.Classical.GSData.endpoint_ge_two
#print axioms GSSpectral.Classical.GSData.endpoint_dual
