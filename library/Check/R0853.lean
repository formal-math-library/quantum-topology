/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Topology.Knot.FundamentalShadowLink.Statements
import Canon.Topology.Knot.FundamentalShadowLink.Proofs

example : type_of% @FundamentalShadowLink.tendsto_log_coloredJonesLeadingAbs := @FundamentalShadowLink.tendsto_log_coloredJonesLeadingAbs_proved
#print axioms FundamentalShadowLink.tendsto_log_coloredJonesLeadingAbs_proved
