import GSSpectral.Elementary.Reproducing
import GSSpectral.Elementary.Weights
import GSSpectral.Skeleton.Endpoint
import GSSpectral.Skeleton.Correlation
import GSSpectral.Skeleton.LittlewoodPaley
import GSSpectral.Skeleton.SchwarzDomination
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
#print axioms GSSpectral.CorrData.Cp_holds
#print axioms GSSpectral.CorrData.endpoint_corr
#print axioms GSSpectral.CorrData.endpoint_corr_dual
#print axioms GSSpectral.radAvg_le
#print axioms GSSpectral.conj_ge_two
#print axioms GSSpectral.conj_lt_two
#print axioms GSSpectral.LPInputs.upper_col
#print axioms GSSpectral.LPInputs.upper_row
#print axioms GSSpectral.LPInputs.upper_mix
#print axioms GSSpectral.LPDuality.lower_col
#print axioms GSSpectral.LPDuality.lower_cap
#print axioms GSSpectral.avg_le_radAvg
#print axioms GSSpectral.LPDirect.lower_col_direct
#print axioms GSSpectral.LPDirect.lower_cap_direct
#print axioms GSSpectral.LPDirect.lower_mix_direct
#print axioms GSSpectral.Classical.lemma21_origin
#print axioms GSSpectral.Classical.lemma21
#print axioms GSSpectral.Classical.GSData.pointwise
#print axioms GSSpectral.Classical.GSData.endpoint_ge_two
#print axioms GSSpectral.Classical.GSData.endpoint_dual
#print axioms GSSpectral.offdiag_le_of_block_nonneg
#print axioms GSSpectral.ActionDominationData.row_domination
#print axioms GSSpectral.ActionDominationData.corr_cs_row
