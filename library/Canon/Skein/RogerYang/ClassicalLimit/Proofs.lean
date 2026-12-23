/-
The classical limit of the skein algebra of arcs and links: proofs of the statements.
-/
import Canon.Bridge.Proofs.RogerYang.MondelloEdges
import Canon.Bridge.Proofs.RogerYang.SpanReduced
import Canon.Lemmas.Algebra.BilinearMul
import Canon.Lemmas.Skein.RogerYang.Classical.MapValues
import Canon.Lemmas.Skein.RogerYang.Classical.PointValues
import Canon.Lemmas.Skein.RogerYang.Poisson.ArcDeterminantsTransfer
import Canon.Lemmas.Skein.RogerYang.Poisson.CommutatorQuotient
import Canon.Lemmas.Skein.RogerYang.Quantum.Characters
import Canon.Lemmas.Skein.RogerYang.Quantum.EvenPart
import Canon.Lemmas.Skein.RogerYang.Quantum.EvenProjection
import Canon.Lemmas.Skein.RogerYang.Quantum.Free
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Step
import Canon.Lemmas.Skein.RogerYang.Quantum.Main
import Canon.Skein.RogerYang.ClassicalLimit.Statements
import Canon.Skein.RogerYang.Injectivity.Proofs
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The classical limit of the skein algebra of arcs and links

## Main results

* `Skein.RogerYang.exists_classicalQuotient_poissonMap`.

The quantisation of decorated Teichmüller space is in
`Canon.Skein.RogerYang.ClassicalLimit.Proofs.Quantisation`, and the statements are proved in
`Canon.Skein.RogerYang.ClassicalLimit.Proofs.Laurent` and `...Proofs.FormalSeries`.
-/

open scoped Manifold ContDiff
open Teichmuller Set

noncomputable section

universe u

namespace Skein.RogerYang

section

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {U : TopologicalSpace.Opens Sbar} {g n : ℕ}

variable {k : Type*} [CommRing k] [Algebra ℂ k]
  {s : (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}
  {u : ↥(range (Subtype.val : U → Sbar))ᶜ →
    (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}

/-- The classical map kills the torsion: it factors through the even part, which has none. -/
theorem map_eq_zero_of_pow_single_smul_eq_zero [IsDomain k]
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hgn : 2 < 2 * g + n)
    (ε : k →ₐ[ℂ] ℂ) {t : k} (ht : t ≠ 0)
    (mul : SkeinModule o _ s u →ₗ[AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)]
      SkeinModule o _ s u →ₗ[AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)]
        SkeinModule o _ s u)
    (hmul : ∀ α β : Link (range (Subtype.val : U → Sbar))ᶜ,
      mul (SkeinModule.mk o _ s u α) (SkeinModule.mk o _ s u β) =
        SkeinModule.mk o _ s u (α.stack β)) :
    ∀ Φ : SkeinModule o (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) s u →+
        DecoratedSpace (Subtype.val : U → Sbar) → ℂ,
      (∀ (z : k) a x, Φ ((AddMonoidAlgebra.single 0 z :
          AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) • a) x = ε z * Φ a x) →
      (∀ (v : ↥(range (Subtype.val : U → Sbar))ᶜ) a x, Φ ((u v).val • a) x =
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x) →
      (∀ a b, Φ (mul a b) = Φ a * Φ b) →
      (∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
          ∀ x, Φ (SkeinModule.mk o _ s u L) x = classicalValue x c a) →
      ∀ (m : ℕ) (x : SkeinModule o _ s u),
        (AddMonoidAlgebra.single 0 t :
          AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) ^ m • x = 0 →
          Φ x = 0 := by
  obtain ⟨P, hP⟩ := Quantum.exists_evenProjection hS.2.2.1 o _ s u
  have hreg : IsSMulRegular (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
      (AddMonoidAlgebra.single 0 t :
        AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) := fun a b h => by
    ext m
    exact mul_left_cancel₀ ht (by simpa [smul_eq_mul] using congrArg (fun z => z.coeff m) h)
  have : CompactSpace Sbar := hS.1.compactSpace
  have hV := hS.2.2.1
  have htor := fun y => Quantum.eq_zero_of_smul_evenProjection hS hgn (fun r hr N x hx =>
    hr.reduceAt_mem_span hV hx) P hP hreg (y := y)
  intro Φ _ _ hm hval m x hx
  exact Quantum.map_eq_zero_of_pow_smul_eq_zero hS.2.1.isEmbedding
    Quantum.parity_add_self Quantum.parity Quantum.parity_stack P hP htor
    (Quantum.span_essential_of_span_reduced (Span.span_reduced_of_isPuncturedSurface o _ s u hS))
    mul hmul Φ hm hval m hx

/-- The map reads off single arcs the determinants at the ends of their lifts. -/
theorem hasArcDeterminants_of_isPuncturedSurface
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n)
    (hn : 1 ≤ n) (ε : k →ₐ[ℂ] ℂ) {c₀ : k} (hs : s.val = AddMonoidAlgebra.single 0 c₀)
    (hc₀ : ε c₀ = 1) (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) {t : k}
    (hdecomp : ∀ c : k, ∃ d, c = algebraMap ℂ k (ε c) + t * d)
    (hspan : Submodule.span (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
      (SkeinModule.mk o _ s u '' {L | ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ),
          L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤) :
    let R := AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)
    let I : Submodule R (SkeinModule o R s u) := LinearMap.range
      ((AddMonoidAlgebra.single 0 t : R) • LinearMap.id (R := R) (M := SkeinModule o R s u))
    ∀ Φ : (SkeinModule o R s u ⧸ I) →+ DecoratedSpace (Subtype.val : U → Sbar) → ℂ,
      (∀ (z : ℂ) a x, Φ (algebraMap ℂ R z • a) x = z * Φ a x) →
      (∀ (v : ↥(range (Subtype.val : U → Sbar))ᶜ) a x, Φ ((u v).val • a) x =
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x) →
      (∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
        IsEssentialParam L c a →
          ∀ x, Φ (I.mkQ (SkeinModule.mk o R s u L)) x = classicalValue x c a) →
      ∀ x, Poisson.HasArcDeterminants x fun L => Φ (I.mkQ (SkeinModule.mk o R s u L)) x := by
  intro R I Φ hz hv hval x
  obtain ⟨W, h₁, h₂, h₃, h₄, h₅, -, -, h₈, p, hpA, hx, harc⟩ :=
    Classical.exists_linkValue o hS hn x
  refine Poisson.HasArcDeterminants.of_exists hS ⟨p, hpA, hx,
    fun L β hβ hL σ l q q' a b hσ hI h0 h1 hl ha hb hla hlb => ?_⟩
  rw [map_mkQ_mk_eq_linkValue ε hs hc₀ hu hdecomp hspan Φ hz hv hval x W h₁ h₂ h₃ h₄ h₅ h₈ L]
  exact harc L β hβ hL σ hσ hI h0 h1 l hl q q' a b ha hb hla hlb

end

/-- The skein algebra has no torsion by `q ^ (1/2) - 1`, and a commutative quotient of it by
`q ^ (1/2) - 1` has a Poisson bracket from
commutators and a Poisson map to the functions on decorated Teichmüller space. -/
theorem exists_classicalQuotient_poissonMap :
    ∃ c : ℝ, c ≠ 0 ∧
    ∀ (Sbar : Type u) [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
      [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (o : Manifold.Orientation (𝓡 2) Sbar)
      (U : TopologicalSpace.Opens Sbar) (g n : ℕ),
      Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n → 1 ≤ n → 2 < 2 * g + n →
    let ι : U → Sbar := Subtype.val
    let V : Set Sbar := (Set.range ι)ᶜ
    ∀ (s : (AddMonoidAlgebra (LaurentPolynomial ℂ) (V →₀ ℤ))ˣ)
      (u : V → (AddMonoidAlgebra (LaurentPolynomial ℂ) (V →₀ ℤ))ˣ),
      s.val = AddMonoidAlgebra.single 0 (LaurentPolynomial.T 1) →
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
    let R := AddMonoidAlgebra (LaurentPolynomial ℂ) (V →₀ ℤ)
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (e : SkeinModule o R s u ≃ₗ[R] A),
      (∀ α β : Link V, e (SkeinModule.mk o R s u (α.stack β)) =
        e (SkeinModule.mk o R s u α) * e (SkeinModule.mk o R s u β)) ∧
      e (SkeinModule.mk o R s u (Link.empty V)) = 1 ∧
      (∀ a b : A, ∃ z, a * b - b * a = (s.val - 1) • z) ∧
      (∀ x : SkeinModule o R s u, (s.val - 1) • x = 0 → x = 0) ∧
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (π : A →ₐ[R] C) (B : PoissonAlgebra R C),
      Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∃ b, a = (s.val - 1) • b) ∧
      (∀ a b z, a * b - b * a = (s.val - 1) • z → B.bracket (π a) (π b) = π z) ∧
    letI : Algebra ℂ C := ((algebraMap R C).comp (algebraMap ℂ R)).toAlgebra
    let P : (C →ₐ[ℂ] DecoratedSpace ι → ℂ) → Prop := fun Φ =>
      (∀ (v : V) x,
        Φ (algebraMap R C (u v).val) x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ)) ∧
      (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
      ∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        IsEssentialParam L k w →
        ∀ x, Φ (π (e (SkeinModule.mk o R s u L))) x = classicalValue x k w
    ∃ Φ, P Φ ∧ (∀ Φ', P Φ' → Φ' = Φ) ∧
      (∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless k w →
        ∀ x, Φ (π (e (SkeinModule.mk o R s u L))) x = classicalValue x k w) ∧
      ∀ oU : Manifold.Orientation (𝓡 2) U, oU.Preserves o ι →
      ∀ (F E : Type) [Fintype F] [Fintype E] [DecidableEq E]
        (T : Surface.IdealTriangulation U F E), T.IsSmooth (𝓡 2) oU →
      let coord : DecoratedSpace ι → E → ℝ := fun x e =>
        Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)
      ∀ (a b : C) (Ga Gb : (E → ℝ) → ℂ),
        ContDiffOn ℝ ∞ Ga {y | ∀ e, 0 < y e} → ContDiffOn ℝ ∞ Gb {y | ∀ e, 0 < y e} →
        (∀ x, Φ a x = Ga (coord x)) → (∀ x, Φ b x = Gb (coord x)) →
        ∀ x, mondelloBracket T (coord x) Ga Gb = (c : ℂ) * Φ (B.bracket a b) x := by
  refine ⟨1 / 32, by norm_num, ?_⟩
  intro Sbar _ _ _ _ o U g n hU hn hgn ι V s u hs hu R
  obtain ⟨mul, ⟨hmul, hassoc, hunit, -⟩, -⟩ :=
    existsUnique_stacking_product_proved o (V := V) hU.2.2.1 R s u
  have := Quantum.isNoetherianRing_laurentPolynomial
  have ht0 : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℂ) ≠ 0 := by
    rw [sub_ne_zero, ← LaurentPolynomial.T_zero]
    exact fun h => one_ne_zero (AddMonoidAlgebra.single_left_injective (R := ℂ) one_ne_zero h)
  obtain ⟨ε, hε, hirr, hdec⟩ := Quantum.exists_laurentCharacter
  have ht : ε (LaurentPolynomial.T 1 - 1) = 0 := by rw [map_sub, hε, map_one, sub_self]
  obtain ⟨-, htf, hdiv, mulC, br, h1, h2, h3, h4, h5, h6, h7, h8, Φ, hΦi, hz, hv, hm, hone, hsm,
      hval⟩ :=
    Quantum.exists_quantisation_of_values (o := o) hU ε hs hε hu hirr ht hdec
      (linkValues_of_isPuncturedSurface o hU hn)
      (Span.span_reduced_of_isPuncturedSurface o R s u hU)
      (independent_values_of_isPuncturedSurface o hU hn hgn) mul hmul hassoc
      (fun x => (hunit x).1) (map_eq_zero_of_pow_single_smul_eq_zero hU hgn ε ht0 mul hmul)
  have e : s.val - 1 = (AddMonoidAlgebra.single 0 (LaurentPolynomial.T 1 - 1) : R) := by
    rw [AddMonoidAlgebra.single_sub, hs, AddMonoidAlgebra.one_def]
  obtain ⟨A, _, _, e₁, C, _, _, f, π, B, he, he1, hf, hf1, hπ, hB, hdiv', hπs, hπk, hπb⟩ :=
    LinearMap.exists_poissonQuotient (t := (AddMonoidAlgebra.single 0
      (LaurentPolynomial.T 1 - 1) : R)) mul (SkeinModule.mk o R s u (Link.empty V)) hassoc hunit
      hdiv mulC br h1 h2 h3 h4 h5 h6 h7 h8
  rw [e]
  refine ⟨A, _, _, e₁, fun α β => by rw [← hmul, he], he1, hdiv', htf, C, _, _, π, B, hπs, hπk, hπb, ?_⟩
  let _ : Algebra ℂ C := ((algebraMap R C).comp (algebraMap ℂ R)).toAlgebra
  intro P
  have hspan : Submodule.span R (SkeinModule.mk o R s u '' {L | ∃ (p q : ℕ)
      (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ),
      L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤ :=
    Quantum.span_essential_of_span_reduced (Span.span_reduced_of_isPuncturedSurface o R s u hU)
  obtain ⟨Φ₁, -, -, -, -, -, -, huniq⟩ :=
    exists_classicalMap_quotient (o := o) hU ε hs hε hu ht hdec
      (linkValues_of_isPuncturedSurface o hU hn) hspan
  have hΦ : Φ = Φ₁ := huniq Φ hz hv fun L p q k w h _ => hval L p q k w h
  have hsmul : ∀ (r : R) a, algebraMap R C r * f a = f (r • a) := fun r a => by
    rw [map_smul, Algebra.smul_def]
  have hsymm : ∀ (r : R), f.symm (algebraMap R C r) =
      r • (LinearMap.range ((AddMonoidAlgebra.single 0 (LaurentPolynomial.T 1 - 1) : R) •
        (LinearMap.id : SkeinModule o R s u →ₗ[R] SkeinModule o R s u))).mkQ
          (SkeinModule.mk o R s u (Link.empty V)) := fun r => by
    rw [← mul_one (algebraMap R C r), ← hf1, hsmul, f.symm_apply_apply]
  let Φ₂ : C →ₐ[ℂ] DecoratedSpace ι → ℂ :=
    { toFun := fun a => Φ (f.symm a)
      map_one' := by rw [← hf1, f.symm_apply_apply, hone]
      map_mul' := fun a b => by
        rw [show a * b = f (mulC (f.symm a) (f.symm b)) by simp [hf], f.symm_apply_apply, hm]
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun z => funext fun x => by
        show Φ (f.symm (algebraMap R C (algebraMap ℂ R z))) x = z
        rw [hsymm, hz, hone]
        simp }
  have hall : ∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ)
      (w : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless k w →
      ∀ x, Φ₂ (π (e₁ (SkeinModule.mk o R s u L))) x = classicalValue x k w :=
    fun L p q k w h x => by
      show Φ (f.symm (π (e₁ _))) x = _
      rw [hπ, f.symm_apply_apply]
      exact hval L p q k w h x
  refine ⟨Φ₂, ⟨fun v x => ?_, fun a => hsm _, fun L p q k w h => hall L p q k w h.1⟩,
    fun Φ' hΦ' => ?_, hall, ?_⟩
  · show Φ (f.symm (algebraMap R C (u v).val)) x = _
    rw [hsymm, hv, hone]
    simp
  · have h := huniq (Φ'.toRingHom.toAddMonoidHom.comp f.toLinearMap.toAddMonoidHom)
      (fun z a x => ?_) (fun v a x => ?_) fun L p q k w h h' x => ?_
    · refine AlgHom.ext fun a => ?_
      show Φ' a = Φ (f.symm a)
      rw [hΦ, ← h]
      exact congrArg Φ' (f.apply_symm_apply a).symm
    · show Φ' (f (_ • a)) x = z * Φ' (f a) x
      rw [← hsmul, map_mul, show algebraMap R C (algebraMap ℂ R z) = algebraMap ℂ C z from rfl,
        Φ'.commutes]
      simp
    · show Φ' (f (_ • a)) x = _ * Φ' (f a) x
      rw [← hsmul, map_mul, Pi.mul_apply, hΦ'.1 v x]
    · show Φ' (f _) x = _
      rw [← hπ]
      exact hΦ'.2.2 L p q k w h' x
  intro oU hoU F E _ _ _ T hT coord a b Ga Gb _ _ hGa hGb x
  obtain ⟨r, hr, hεr⟩ := Poisson.exists_laurentQuotient hs
  show _ = _ * Φ (f.symm (B.bracket a b)) x
  rw [show B.bracket a b = f (br (f.symm a) (f.symm b)) by rw [← hB]; simp, f.symm_apply_apply]
  push_cast
  refine Poisson.mondelloBracket_eq_of_isSmooth (o := o) hU ε (t := LaurentPolynomial.T 1 - 1)
    hs hε hu hdec hspan (Submodule.mkQ_surjective _) ?_ mul hmul h2 hr h3 h5 h6 h8
    hΦi hz hv hm hone hsm
    (fun L p q c w h => hval L p q c w h)
    (hasArcDeterminants_of_isPuncturedSurface hU hn ε hs hε hu hdec hspan Φ hz hv
      fun L p q c w h _ => hval L p q c w h)
    hoU T hT (by rw [hεr ε hε]; norm_num) hGa hGb x
  intro a
  induction a using Submodule.Quotient.induction_on with
  | _ a => exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩

end Skein.RogerYang
