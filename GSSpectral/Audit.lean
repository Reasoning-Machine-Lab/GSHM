import GSSpectral.Elementary.Reproducing
import GSSpectral.Elementary.Weights
import GSSpectral.Skeleton.Endpoint
import GSSpectral.Skeleton.Correlation
import GSSpectral.Skeleton.LittlewoodPaley
import GSSpectral.Skeleton.SchwarzDomination
import GSSpectral.LittlewoodPaley
import GSSpectral.Classical.Lemma21
import GSSpectral.Classical.Endpoint
import GSSpectral.External
import GSSpectral.Operator.LittlewoodPaley
import GSSpectral.Operator.LpBound
import GSSpectral.Operator.OneScale
import GSSpectral.Operator.OneScaleBound
import GSSpectral.Operator.QuadraticForm
import GSSpectral.Operator.MainBound
import GSSpectral.Operator.HeatBands
import GSSpectral.Operator.SignBound
import GSSpectral.Operator.KernelMain

/-! Axiom audit: every result below should depend only on `propext`, `Classical.choice`
and `Quot.sound`, and on the approved external axioms of `GSSpectral/External.lean` (listed before
the results of `Operator/`, which use them). All other analytic inputs are explicit hypotheses (structure fields). -/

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
#print axioms GSSpectral.LPInputs.upper_cap
#print axioms GSSpectral.LPDuality.lower_col
#print axioms GSSpectral.LPDuality.lower_cap
#print axioms GSSpectral.avg_le_radAvg
#print axioms GSSpectral.LPDirect.lower_col_direct
#print axioms GSSpectral.LPDirect.lower_cap_direct
#print axioms GSSpectral.LPDirect.lower_mix_direct
#print axioms GSSpectral.LPDirect.twoSided_cap
#print axioms GSSpectral.LPDirect.twoSided_col
#print axioms GSSpectral.LPDirect.twoSided_mix
#print axioms GSSpectral.Classical.lemma21_origin
#print axioms GSSpectral.Classical.lemma21
#print axioms GSSpectral.Classical.GSData.pointwise
#print axioms GSSpectral.Classical.GSData.endpoint_ge_two
#print axioms GSSpectral.Classical.GSData.endpoint_dual
#print axioms GSSpectral.offdiag_le_of_block_nonneg
#print axioms GSSpectral.ActionDominationData.row_domination
#print axioms GSSpectral.ActionDominationData.corr_cs_row
#print axioms GSSpectral.Operator.khintchine_capNorm_le_radMoment
#print axioms GSSpectral.Operator.radMoment_le_khintchine_capNorm
#print axioms GSSpectral.Operator.maximalErgodic_dual
#print axioms GSSpectral.Operator.lorentz_hausdorffYoung
#print axioms GSSpectral.Operator.singVal_star
#print axioms GSSpectral.Operator.singVal_add_le
#print axioms GSSpectral.Operator.lintegral_singVal_rpow
#print axioms GSSpectral.Operator.traceGauge_one_mul_le_lintegral_singVal
#print axioms GSSpectral.Operator.trace_sqrt_mul_sqrt_le
#print axioms GSSpectral.Operator.capNorm_le_of_signSum_le
#print axioms GSSpectral.Operator.traceGauge_sum_le_capNorm
#print axioms GSSpectral.Operator.signSum_le_of_hasMikhlinCalculus
#print axioms GSSpectral.Operator.littlewoodPaley_of_hasMikhlinCalculus
#print axioms GSSpectral.Operator.capNorm_le_of_oneScale
#print axioms GSSpectral.Operator.traceGauge_sum_pieces_le
#print axioms GSSpectral.Operator.linearMap_star_mul_eq_corr
#print axioms GSSpectral.Operator.lorentzGauge_mul_weight_le_maxOrigin
#print axioms GSSpectral.Operator.traceGauge_one_mul_le_lorentzGauge
#print axioms GSSpectral.Operator.exists_kernel_lorentzGauge_le
#print axioms GSSpectral.Operator.quadraticForm_le_iSup_semigroup
#print axioms GSSpectral.Operator.traceGauge_sum_pieces_le_of_two_lt
#print axioms GSSpectral.Operator.traceGauge_two_sum_pieces_le
#print axioms GSSpectral.Operator.traceGauge_sum_pieces_le_of_lt_two
#print axioms GSSpectral.Operator.martingaleTransform_le
#print axioms GSSpectral.Operator.finiteTrace_rotaDilation
#print axioms GSSpectral.Operator.traceGauge_interpolation
#print axioms GSSpectral.Operator.heatBand_signSum_le_of_finite
#print axioms GSSpectral.Operator.traceGauge_sum_le
#print axioms GSSpectral.Operator.traceGauge_sum_apply_le_capNorm
#print axioms GSSpectral.Operator.semigroup_gns
#print axioms GSSpectral.Operator.heatBand_multiplier_le_of_two_lt
#print axioms GSSpectral.Operator.heatBand_multiplier_le_of_lt_two
#print axioms GSSpectral.Operator.heatBand_signSum_le_of_two_lt
#print axioms GSSpectral.Operator.oneScale_of_rings
#print axioms GSSpectral.Operator.heatBand_kernel_of_two_lt
#print axioms GSSpectral.Operator.heatBand_kernel_of_lt_two
