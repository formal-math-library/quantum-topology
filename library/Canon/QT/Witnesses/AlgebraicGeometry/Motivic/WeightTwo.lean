import Canon.AlgebraicGeometry.Motivic.WeightTwo
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Inverse

universe u

open AlgebraicGeometry Order

namespace QT.Witnesses.AlgebraicGeometry.Motivic.WeightTwo

section General

variable (X : Scheme.{u}) [IsIntegral X]
  (hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z))

open Classical in
/-- `Γ(X;2)` for an integral scheme with finitely many prime divisors and no codimension-two
points: `Res` is the tame symbol (finitely supported since `X(1)` is finite) and `div = 0`. -/
noncomputable def ofFiniteCodimOne [IsNoetherian X] [Finite {z : X // coheight z = 1}]
    (h2 : IsEmpty {w : X // coheight w = 2}) : X.WeightTwoMotivicComplex hX :=
  letI := Fintype.ofFinite {z : X // coheight z = 1}
  { res := AddMonoidHom.mk' (fun t => DFinsupp.equivFunOnFintype.symm (X.tameSymbol hX t))
      fun s t => DFinsupp.ext fun y => by
        show X.tameSymbol hX (s + t) y = X.tameSymbol hX s y + X.tameSymbol hX t y
        rw [map_add, Pi.add_apply]
    res_apply := fun _ _ => rfl
    div := 0
    div_single := fun _ w => h2.elim w
    div_single_of_not := fun _ w => h2.elim w }

end General

section DVR

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Every point of `Spec R`, `R` a DVR, has codimension at most one. -/
theorem coheight_le_one (z : Spec (.of R)) : coheight z ≤ 1 := by
  have : z.asIdeal.IsPrime := z.isPrime
  have h := z.asIdeal.height_le_ringKrullDim_of_isPrime
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one, idealHeight_eq_coheight] at h
  exact_mod_cast h

/-- A codimension-one point of `Spec R` is the closed point: its prime is `𝔪`. -/
theorem asIdeal_eq_maximalIdeal (z : Spec (.of R)) (hz : coheight z = 1) :
    z.asIdeal = IsLocalRing.maximalIdeal R := by
  have hne : z.asIdeal ≠ ⊥ :=
    Ideal.ne_bot_of_height_eq_one (by rw [idealHeight_eq_coheight, hz])
  have : z.asIdeal.IsMaximal := z.isPrime.isMaximal hne
  exact IsLocalRing.eq_maximalIdeal this

/-- The stalk of `Spec R` at a codimension-one point is a DVR (it is `R_𝔪 ≅ R`). -/
theorem stalk_isDVR (z : Spec (.of R)) (hz : coheight z = 1) :
    IsDiscreteValuationRing ((Spec (.of R)).presheaf.stalk z) := by
  have : z.asIdeal.IsPrime := z.isPrime
  let : Algebra R ((Spec (.of R)).presheaf.stalk z) := StructureSheaf.stalkAlgebra R z
  have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk z) z.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of R) z
  have hne : z.asIdeal ≠ ⊥ :=
    Ideal.ne_bot_of_height_eq_one (by rw [idealHeight_eq_coheight, hz])
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hne _

instance finite_codimOne : Finite {z : Spec (.of R) // coheight z = 1} :=
  have : Subsingleton {z : Spec (.of R) // coheight z = 1} :=
    ⟨fun a b => Subtype.ext <| PrimeSpectrum.ext <| by
      rw [asIdeal_eq_maximalIdeal R a.1 a.2, asIdeal_eq_maximalIdeal R b.1 b.2]⟩
  Finite.of_subsingleton

theorem isEmpty_codimTwo : IsEmpty {w : Spec (.of R) // coheight w = 2} :=
  ⟨fun w => by
    have h := coheight_le_one R w.1
    rw [w.2] at h
    exact absurd h (by decide)⟩

/-- `Γ(Spec R;2) = (B₂(K) → Λ²K* → κ* → 0)` for a DVR `R`: `Res` is the tame symbol at the
closed point, `div = 0` (no codimension-two points). -/
noncomputable def specDVR :
    (Spec (.of R)).WeightTwoMotivicComplex (stalk_isDVR R) :=
  ofFiniteCodimOne _ _ (isEmpty_codimTwo R)

end DVR

/-- The weight-two motivic complex of the formal disc `Spec ℚ⟦t⟧`:
`B₂(ℚ((t))) --δ--> Λ²ℚ((t))* --Res--> ℚ* --> 0`, `Res` the tame symbol at `t = 0`
(Fock–Goncharov, Cluster ensembles, §6.4, eq. (96), for `X` the spectrum of a DVR). -/
noncomputable def formalDisc :
    (Spec (.of (PowerSeries ℚ))).WeightTwoMotivicComplex (stalk_isDVR (PowerSeries ℚ)) :=
  specDVR (PowerSeries ℚ)

end QT.Witnesses.AlgebraicGeometry.Motivic.WeightTwo
