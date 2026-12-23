import Canon.Other.Proofs.Lemmas.Skein.LaminationNumbering
import Canon.Other.Proofs.Lemmas.Skein.LocalizedSkein
import Canon.Other.Proofs.Lemmas.Skein.MarkedBar
import Canon.Other.Proofs.Skein.Marked.QuantumAlgebra

/-!
# The bar involution on the localised skein algebra

Over a ring with an automorphism exchanging `v` and `v⁻¹`, reversal of the crossing data is a ring
map of the Muller algebra to its opposite. It extends to the localised skein algebra, and it fixes
the quantum bangles, bands and bracelets when the marked points are on the boundary.
-/

noncomputable section

open Polynomial MulOpposite
open scoped LaurentPolynomial

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

section General

variable {R : Type*} [CommRing R] {v : Rˣ}

/-- A ring map which carries `v` to `v'` carries the Muller algebra at `v` to the one at `v'`,
sending each link to itself. -/
lemma MullerAlgebra.exists_changeScalars {R' : Type*} [CommRing R'] {v' : R'ˣ} (σ : R →+* R')
    (hσ : Units.map (σ : R →* R') v = v') :
    ∃ ψ : MullerAlgebra S R v →+* MullerAlgebra S R' v',
      (∀ r, ψ (algebraMap R _ r) = algebraMap R' _ (σ r)) ∧
        ∀ L, ψ (mk R v L) = mk R' v' L := by
  let _ : Algebra R (MullerAlgebra S R' v') :=
    ((algebraMap R' (MullerAlgebra S R' v')).comp σ).toAlgebra' fun r x =>
      Algebra.commutes (σ r) x
  have halg : ∀ r, algebraMap R (MullerAlgebra S R' v') r = algebraMap R' _ (σ r) := fun _ => rfl
  have hz : ∀ n : ℤ, σ ((v ^ n : Rˣ) : R) = ((v' ^ n : R'ˣ) : R') := fun n => by
    rw [← hσ, ← map_zpow]
    rfl
  let g : FreeAlgebra R (Link S) →ₐ[R] MullerAlgebra S R' v' :=
    FreeAlgebra.lift R fun L => mk R' v' L
  have hmk : ∀ {a b : FreeAlgebra R' (Link S)}, mullerRelation S R' v' a b →
      RingQuot.mkAlgHom R' (mullerRelation S R' v') a = RingQuot.mkAlgHom R' _ b :=
    fun h => RingQuot.mkAlgHom_rel R' h
  have hg : ∀ a b, mullerRelation S R v a b → g a = g b := by
    rintro a b (⟨L, L', h, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨X, Y, L, h, rfl, rfl⟩ |
      ⟨L, L', h, rfl, rfl⟩ | ⟨L, LA, LB, h, rfl, rfl⟩ | ⟨L, L', h, rfl, rfl⟩ |
      ⟨L, h, rfl, rfl⟩) <;>
      simp only [g, map_mul, map_smul, map_add, map_one, map_zero, FreeAlgebra.lift_ι_apply]
    · exact hmk (.inl ⟨_, _, h, rfl, rfl⟩)
    · simpa [mk] using hmk (.inr (.inl ⟨rfl, rfl⟩))
    · simpa [mk] using hmk (.inr (.inr (.inl ⟨_, _, _, h, rfl, rfl⟩)))
    · refine (hmk (.inr (.inr (.inr (.inl ⟨_, _, h, rfl, rfl⟩))))).trans ?_
      rw [map_smul, Algebra.smul_def, Algebra.smul_def, halg, hz]
      rfl
    · refine (hmk (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h, rfl, rfl⟩)))))).trans ?_
      rw [map_add, map_smul, map_smul]
      simp only [Algebra.smul_def, halg, hz]
      rfl
    · refine (hmk (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h, rfl, rfl⟩))))))).trans ?_
      rw [map_smul]
      simp only [Algebra.smul_def, halg, map_sub σ, map_neg σ, hz]
      rfl
    · simpa [mk] using hmk (.inr (.inr (.inr (.inr (.inr (.inr ⟨L, h, rfl, rfl⟩))))))
  refine ⟨(RingQuot.liftAlgHom R ⟨g, fun a b h => hg a b h⟩).toRingHom, fun r => ?_, fun L => ?_⟩
  · exact ((RingQuot.liftAlgHom R ⟨g, fun a b h => hg a b h⟩).commutes r).trans (halg r)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

variable (σ : R →+* R) (hσ : Units.map (σ : R →* R) v⁻¹ = v)

include hσ in
/-- With a scalar map exchanging `v⁻¹` and `v`, reversing crossing data is a ring map of the
Muller algebra to its opposite. -/
lemma MullerAlgebra.exists_semilinearBar :
    ∃ β : MullerAlgebra S R v →+* (MullerAlgebra S R v)ᵐᵒᵖ,
      (∀ r, β (algebraMap R _ r) = op (algebraMap R _ (σ r))) ∧
        ∀ L, β (mk R v L) = op (mk R v L.reverse) := by
  obtain ⟨φ, hφ⟩ := exists_barHom v S
  obtain ⟨ψ, hψr, hψ⟩ := exists_changeScalars (S := S) σ hσ
  refine ⟨(RingHom.op ψ).comp φ.toRingHom, fun r => ?_, fun L => ?_⟩
  · show op (ψ (unop (φ (algebraMap R _ r)))) = _
    rw [φ.commutes]
    exact congrArg op (hψr r)
  · show op (ψ (unop (φ (mk R v L)))) = _
    rw [hφ, unop_op, hψ]

/-- A ring map of the Muller algebra which carries the scalars to central elements and the
boundary curves to units extends to the localised skein algebra. -/
lemma exists_localized_ringHom {A : Type*} [Ring A] (f : MullerAlgebra S R v →+* A)
    (hc : ∀ r x, f (algebraMap R _ r) * x = x * f (algebraMap R _ r))
    (hu : ∀ L : Link S, L.IsBoundaryCurve → IsUnit (f (MullerAlgebra.mk R v L))) :
    ∃ g : LocalizedSkeinAlgebra S R v →+* A,
      ∀ x, g (MullerAlgebra.toLocalized R v x) = f x := by
  let _ : Algebra R A := (f.comp (algebraMap R _)).toAlgebra' hc
  exact ⟨(liftLocalized { f with commutes' := fun _ => rfl } hu).toRingHom,
    fun x => liftLocalized_toLocalized { f with commutes' := fun _ => rfl } hu x⟩

variable {β : MullerAlgebra S R v →+* (MullerAlgebra S R v)ᵐᵒᵖ}
  (hr : ∀ r, β (algebraMap R _ r) = op (algebraMap R _ (σ r)))
  (hL : ∀ L, β (MullerAlgebra.mk R v L) = op (MullerAlgebra.mk R v L.reverse))

include hr in
lemma bar_aeval {x : MullerAlgebra S R v} (hx : β x = op x) {q : R[X]} (hq : q.map σ = q) :
    β (aeval x q) = op (aeval x q) := by
  suffices h : ∀ p : R[X], β (aeval x p) = op (aeval x (p.map σ)) by rw [h, hq]
  intro p
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, Polynomial.map_add, map_add, op_add]
  | monomial n c =>
    rw [aeval_monomial, map_mul, map_pow, hr, hx, ← op_pow, ← op_mul, map_monomial, aeval_monomial]
    exact congrArg op (Algebra.commutes (σ c) (x ^ n)).symm

include hσ hr hL in
/-- The bar involution fixes the products attached to a lamination through polynomials with
coefficients fixed by the scalar map. -/
lemma IntegerLamination.bar_quantumProduct (hS : S.BoundaryMarked) (p : ℕ → R[X])
    (hp : ∀ a, (p a).map σ = p a) (μ : IntegerLamination S) :
    β (μ.quantumProduct R v p) = op (μ.quantumProduct R v p) := by
  have hcomp : ∀ i, β (MullerAlgebra.mk R v (μ.componentLink i)) =
      op (MullerAlgebra.mk R v (μ.componentLink i)) := fun i => by
    have e : (μ.componentLink i).reverse = μ.componentLink i := by
      simp [Link.reverse, componentLink]
    rw [hL, e]
  have hfac : ∀ i, β (μ.factor p i) = op (μ.factor p i) := fun i => by
    refine bar_aeval σ hr (hcomp i) ?_
    cases μ.isArc i <;> simp [hp]
  set l := List.ofFn (id : Fin μ.numCurves → _)
  set m := fun a b => (μ.weight a * μ.weight b : ℤ) * μ.pairTwist a b
  have hskew : ∀ a b, a ≠ b → m b a = -m a b := fun a b hab => by
    simp only [m, μ.pairTwist_swap hS hab]
    ring
  have hperm := twisted_prod_eq_of_perm m (μ.factor (v := v) p)
    (fun a b hab => μ.factor_mul_factor hS p hab) hskew (List.reverse_perm l)
  have hrev : pairSum m l.reverse = -pairSum m l := by
    have app : ∀ (l : List (Fin μ.numCurves)) a,
        pairSum m (l ++ [a]) = pairSum m l + (l.map fun b => m b a).sum := by
      intro l a
      induction l with
      | nil => simp [pairSum]
      | cons c l ih => simp [pairSum, ih]; ring
    have key : ∀ l : List (Fin μ.numCurves), l.Nodup →
        pairSum m l.reverse = -pairSum m l := by
      intro l hl
      induction l with
      | nil => simp [pairSum]
      | cons a l ih =>
        rw [List.nodup_cons] at hl
        rw [List.reverse_cons, app, ih hl.2, pairSum, List.map_reverse, List.sum_reverse, neg_add,
          add_comm]
        congr 1
        rw [List.map_congr_left fun b hb => hskew a b fun e => hl.1 (e ▸ hb)]
        rw [List.sum_neg, List.map_map]
        rfl
    exact key l (List.nodup_ofFn.2 Function.injective_id)
  have hz : ∀ n : ℤ, σ ((v ^ n : Rˣ) : R) = ((v ^ (-n) : Rˣ) : R) := fun n => by
    have h := congrArg (fun u : Rˣ => ((u ^ (-n) : Rˣ) : R)) hσ
    simp only [← map_zpow, inv_zpow', neg_neg] at h
    exact h
  rw [μ.quantumProduct_eq_pairSum, Algebra.smul_def, map_mul, hr, hz, neg_neg, map_list_prod,
    List.map_map, show ⇑β ∘ μ.factor (v := v) p = op ∘ μ.factor (v := v) p from funext hfac,
    ← List.map_map]
  rw [show (List.map op ((List.map (μ.factor (v := v) p) l))).prod =
      op ((l.reverse.map (μ.factor (v := v) p)).prod) from unop_injective (by
        rw [unop_list_prod, unop_op, List.map_map, List.map_reverse]
        simp [Function.comp_def])]
  rw [← op_mul, ← Algebra.commutes, ← Algebra.smul_def]
  refine congrArg op ?_
  rw [hrev, neg_neg] at hperm
  exact hperm

end General

/-- The scalar map `v ↦ v⁻¹` of `ℤ[v, v⁻¹]` carries `v⁻¹` to `v`. -/
lemma map_invert_halfVariable :
    Units.map ((LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹])
      halfVariable⁻¹ = halfVariable := by
  ext1
  show LaurentPolynomial.invert (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1
  simp

/-- The bar involution of the localised skein algebra over `ℤ[q^(±1/2)]`: a ring map to the
opposite algebra that inverts `q^(1/2)`, reverses the crossing data of each link and, when the
marked points are on the boundary, fixes all quantum bangles and bracelets. -/
theorem exists_localizedBar (S : MarkedSurface) :
    ∃ β : LocalizedSkeinAlgebra S ℤ[T;T⁻¹] halfVariable →+*
        (LocalizedSkeinAlgebra S ℤ[T;T⁻¹] halfVariable)ᵐᵒᵖ,
      (∀ r, β (algebraMap ℤ[T;T⁻¹] _ r) =
        op (algebraMap ℤ[T;T⁻¹] _ (LaurentPolynomial.invert r))) ∧
      (∀ L, β (MullerAlgebra.toLocalized _ _ (MullerAlgebra.mk _ _ L)) =
        op (MullerAlgebra.toLocalized _ _ (MullerAlgebra.mk _ _ L.reverse))) ∧
      (S.BoundaryMarked → ∀ μ : IntegerLamination S,
        β (MullerAlgebra.toLocalized _ _ (μ.quantumBangle _ halfVariable)) =
          op (MullerAlgebra.toLocalized _ _ (μ.quantumBangle _ halfVariable)) ∧
        β (MullerAlgebra.toLocalized _ _ (μ.quantumBracelet _ halfVariable)) =
          op (MullerAlgebra.toLocalized _ _ (μ.quantumBracelet _ halfVariable))) := by
  set σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom
  obtain ⟨β, hr, hL⟩ := MullerAlgebra.exists_semilinearBar (S := S) σ map_invert_halfVariable
  let f := (RingHom.op (MullerAlgebra.toLocalized (S := S) ℤ[T;T⁻¹] halfVariable).toRingHom).comp β
  have hf : ∀ x, f x = op (MullerAlgebra.toLocalized _ _ (unop (β x))) := fun _ => rfl
  obtain ⟨g, hg⟩ := exists_localized_ringHom f (fun r x => unop_injective (by
      rw [hf, hr, unop_op, AlgHom.commutes, unop_mul, unop_mul, unop_op]
      exact (Algebra.commutes _ _).symm))
    fun L hB => by
      rw [hf, hL, unop_op]
      exact (isUnit_toLocalized_boundaryCurve L.reverse hB).op
  refine ⟨g, fun r => ?_, fun L => ?_, fun hS μ => ⟨?_, ?_⟩⟩
  · rw [← (MullerAlgebra.toLocalized ℤ[T;T⁻¹] halfVariable).commutes r, hg, hf, hr, unop_op,
      AlgHom.commutes]
    rfl
  · rw [hg, hf, hL, unop_op]
  · rw [hg, hf, IntegerLamination.quantumBangle, IntegerLamination.bar_quantumProduct σ
      map_invert_halfVariable hr hL hS _ (fun a => by simp), unop_op]
  · rw [hg, hf, IntegerLamination.quantumBracelet, IntegerLamination.bar_quantumProduct σ
      map_invert_halfVariable hr hL hS _ (fun a => Chebyshev.map_C σ a), unop_op]

end Canon.MarkedSurface

end
