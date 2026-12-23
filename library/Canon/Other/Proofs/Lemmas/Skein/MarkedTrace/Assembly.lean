import Canon.Other.Proofs.Lemmas.Algebra.TriangularGeneration
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryPieces
import Canon.Other.Proofs.Skein.ChekhovFock.Algebra
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra.Reduced
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# The reduced skein algebra from a trace

A trace of the skein algebra of a marked surface into the quantum torus of a gluing, with
nonnegative coordinates at the first corners, becomes multiplicative on the reduced algebra once
the exponents with a positive such coordinate are dropped. If colourings without a strand parallel
to the boundary span the reduced algebra, with tops at their signed exponents, this map is
injective, and the reduced algebra is an Ore domain, as is each of its retracts.

In the skein algebra itself the tops of the trace are the crossing numbers, which are additive in
the colouring. So the colourings that generate those without a parallel strand give generators of
the reduced algebra.

## Main results

* `Canon.MarkedSurface.finiteType_and_ore_reduced_of_trace`
-/

noncomputable section

open scoped nonZeroDivisors

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F}

/-- The corner coordinates are additive on balanced vectors. -/
theorem corner_add {x y : E → ℤ} (hx : G.IsBalanced x) (hy : G.IsBalanced y) (h : F × Fin 3) :
    G.corner (x + y) h = G.corner x h + G.corner y h := by
  have h₁ := two_mul_corner hx h
  have h₂ := two_mul_corner hy h
  have h₃ := two_mul_corner (hx.add hy) h
  simp only [Pi.add_apply] at h₃
  omega

variable (G)

/-- The coordinates at the first corners vanish. -/
def IsFlat (y : E → ℤ) : Prop := ∀ k, G.IsBoundarySide (nextSide k) → G.corner y k = 0

/-- A balanced vector with nonnegative coordinates at the first corners. -/
def IsFirstNonneg (y : E → ℤ) : Prop :=
  G.IsBalanced y ∧ ∀ k, G.IsBoundarySide (nextSide k) → 0 ≤ G.corner y k

/-- The zero vector is flat. -/
theorem isFlat_zero : G.IsFlat 0 := fun k _ => by simp [corner]

variable {G}

/-- A sum of vectors with nonnegative first coordinates is flat exactly when both are flat. -/
theorem IsFirstNonneg.isFlat_add_iff {x y : E → ℤ} (hx : G.IsFirstNonneg x)
    (hy : G.IsFirstNonneg y) : G.IsFlat (x + y) ↔ G.IsFlat x ∧ G.IsFlat y := by
  simp only [IsFlat, corner_add hx.1 hy.1]
  refine ⟨fun h => ⟨fun k hk => ?_, fun k hk => ?_⟩,
    fun h k hk => by rw [h.1 k hk, h.2 k hk, add_zero]⟩ <;>
  · have := hx.2 k hk
    have := hy.2 k hk
    have := h k hk
    omega

variable [Fintype E] {K : Type*} [Field K] {ω : Kˣ}

open scoped Classical in
variable (G ω) in
/-- The projection of the quantum torus to the monomials with flat exponents. -/
def flatPart : G.ChekhovFockAlgebra ω →+ G.ChekhovFockAlgebra ω where
  toFun x := (BasedQuantumTorus.basis ω G.skewAdjacency).repr.symm
    (((BasedQuantumTorus.basis ω G.skewAdjacency).repr x).filter G.IsFlat)
  map_zero' := by rw [map_zero, Finsupp.filter_zero, map_zero]
  map_add' x y := by rw [map_add, Finsupp.filter_add, map_add]

open scoped Classical in
/-- The coefficients of the flat part. -/
theorem repr_flatPart (x : G.ChekhovFockAlgebra ω) :
    (BasedQuantumTorus.basis ω G.skewAdjacency).repr (flatPart G ω x) =
      ((BasedQuantumTorus.basis ω G.skewAdjacency).repr x).filter G.IsFlat :=
  LinearEquiv.apply_symm_apply _ _

/-- The flat part is linear. -/
theorem flatPart_smul (r : K) (x : G.ChekhovFockAlgebra ω) :
    flatPart G ω (r • x) = r • flatPart G ω x := by
  classical
  apply (BasedQuantumTorus.basis ω G.skewAdjacency).repr.injective
  ext y
  simp [repr_flatPart, Finsupp.filter_apply]

/-- The flat part fixes the unit. -/
theorem flatPart_one : flatPart G ω 1 = 1 := by
  classical
  apply (BasedQuantumTorus.basis ω G.skewAdjacency).repr.injective
  rw [repr_flatPart, ← BasedQuantumTorus.monomial_zero ω G.skewAdjacency,
    BasedQuantumTorus.basis_repr_monomial, Finsupp.filter_single_of_pos G.IsFlat G.isFlat_zero]

/-- On elements with nonnegative first coordinates the flat part is multiplicative. -/
theorem flatPart_mul (x y : G.ChekhovFockAlgebra ω)
    (hx : ∀ a, (BasedQuantumTorus.basis ω G.skewAdjacency).repr x a ≠ 0 → G.IsFirstNonneg a)
    (hy : ∀ a, (BasedQuantumTorus.basis ω G.skewAdjacency).repr y a ≠ 0 →
      G.IsFirstNonneg a) :
    flatPart G ω (x * y) = flatPart G ω x * flatPart G ω y := by
  classical
  apply (BasedQuantumTorus.basis ω G.skewAdjacency).repr.injective
  ext c
  rw [repr_flatPart, Finsupp.filter_apply, BasedQuantumTorus.repr_mul, BasedQuantumTorus.repr_mul,
    repr_flatPart, repr_flatPart, Finsupp.support_filter, Finsupp.support_filter,
    Finset.sum_filter]
  simp only [Finset.sum_filter]
  by_cases hc : G.IsFlat c
  · rw [if_pos hc]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases hfa : G.IsFlat a
    · rw [if_pos hfa]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hfb : G.IsFlat b
      · rw [if_pos hfb, Finsupp.filter_apply_pos _ _ hfa, Finsupp.filter_apply_pos _ _ hfb]
      · rw [if_neg hfb, if_neg]
        rintro rfl
        exact hfb (((hx a (Finsupp.mem_support_iff.1 ha)).isFlat_add_iff
          (hy b (Finsupp.mem_support_iff.1 hb))).1 hc).2
    · rw [if_neg hfa]
      refine Finset.sum_eq_zero fun b hb => if_neg ?_
      rintro rfl
      exact hfa (((hx a (Finsupp.mem_support_iff.1 ha)).isFlat_add_iff
        (hy b (Finsupp.mem_support_iff.1 hb))).1 hc).1
  · rw [if_neg hc]
    refine (Finset.sum_eq_zero fun a ha => ?_).symm
    split_ifs with hfa
    · refine Finset.sum_eq_zero fun b hb => ?_
      split_ifs with hfb hab <;> try rfl
      exact absurd (hab ▸ ((hx a (Finsupp.mem_support_iff.1 ha)).isFlat_add_iff
        (hy b (Finsupp.mem_support_iff.1 hb))).2 ⟨hfa, hfb⟩) hc
    · rfl

/-- The colourings without a strand parallel to the boundary. -/
def reducedColourings (G : TriangleGluing E F) : Set (F × Fin 3 → ℕ) :=
  {c | G.IsCornerData (fun k => (c k : ℤ)) ∧ ¬G.HasBoundaryChain c}

omit [Fintype E] in
/-- The empty colouring has no parallel strand. -/
theorem zero_mem_reducedColourings (G : TriangleGluing E F) : 0 ∈ G.reducedColourings :=
  ⟨fun _ _ _ => by simp, fun ⟨_, _, h, _⟩ => lt_irrefl 0 h⟩

end Canon.TriangleGluing

namespace Canon.MarkedSurface

open TriangleGluing

variable (S : MarkedSurface) {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {A : Rˣ}
  {E F K : Type*} [Fintype E]
  [Fintype F] [Field K] {G : TriangleGluing E F} {φ : R →+* K} {ω : Kˣ}

/-- Spanning colourings, tops at signed exponents and nonnegative first coordinates make every
retract of the reduced algebra an Ore domain. -/
private theorem isDomain_and_ore_reduced (hG : G.HasNoEar) (hφ : Function.Injective φ)
    (f : S.MarkedSkeinAlgebra R A →+* G.ChekhovFockAlgebra ω)
    (hf : ∀ (r : R) a, f (r • a) = φ r • f a)
    (hnn : ∀ a y, (BasedQuantumTorus.basis ω G.skewAdjacency).repr (f a) y ≠ 0 →
      G.IsFirstNonneg y)
    (hpar : ∀ α h, S.HasBoundaryParallelArc α → ∀ y,
      (BasedQuantumTorus.basis ω G.skewAdjacency).repr
        (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 → ¬G.IsFlat y)
    (cl : (F × Fin 3 → ℕ) → S.ReducedSkeinAlgebra R A)
    (htop : ∀ c ∈ G.reducedColourings, ∀ H, G.IsHug c H →
      ∃ a, S.toReducedSkeinAlgebra R A a = cl c ∧
        (BasedQuantumTorus.basis ω G.skewAdjacency).repr
          (f a) (G.signedExponent c H) ≠ 0 ∧
        ∀ y, (BasedQuantumTorus.basis ω G.skewAdjacency).repr (f a) y ≠ 0 → G.IsFlat y →
          y ≤ G.signedExponent c H)
    (hspan : Submodule.span R (cl '' G.reducedColourings) = ⊤)
    (hfilt : ∀ c ∈ G.reducedColourings, ∀ c' ∈ G.reducedColourings, cl c * cl c' ∈
      Submodule.span R
        (cl '' {d | d ∈ G.reducedColourings ∧ ∑ k, d k ≤ ∑ k, c k + ∑ k, c' k}))
    (incl : B →ₐ[R] S.ReducedSkeinAlgebra R A) (proj : S.ReducedSkeinAlgebra R A →ₐ[R] B)
    (hproj : proj.comp incl = AlgHom.id R B) :
    IsDomain B ∧ Nonempty (OreLocalization.OreSet B⁰) ∧
      Nonempty (OreLocalization.OreSet Bᵐᵒᵖ⁰) := by
  classical
  let e := BasedQuantumTorus.basis ω G.skewAdjacency
  let g : S.MarkedSkeinAlgebra R A →+* G.ChekhovFockAlgebra ω :=
    { toFun := fun a => flatPart G ω (f a)
      map_zero' := by simp
      map_add' := fun a a' => by simp
      map_one' := by simp [flatPart_one]
      map_mul' := fun a a' => by
        rw [map_mul, flatPart_mul _ _ (hnn a) (hnn a')] }
  have hg : ∀ a, g a = flatPart G ω (f a) := fun _ => rfl
  have hg0 : ∀ ⦃a a'⦄, S.reducedRelation R A a a' → g a = g a' := by
    rintro a a' ⟨α, h, hα, rfl, rfl⟩
    rw [map_zero, hg]
    refine (BasedQuantumTorus.basis ω G.skewAdjacency).repr.injective ?_
    rw [repr_flatPart, map_zero]
    refine Finsupp.ext fun y => ?_
    rw [Finsupp.filter_apply, Finsupp.zero_apply, ite_eq_right_iff]
    exact fun hy => by_contra fun hne => hpar α h hα y hne hy
  let Ψ : S.ReducedSkeinAlgebra R A →+* G.ChekhovFockAlgebra ω :=
    RingQuot.lift ⟨g, hg0⟩
  have hq : ∀ a, Ψ (S.toReducedSkeinAlgebra R A a) = g a := fun a => by
    change RingQuot.lift ⟨g, hg0⟩ ((RingQuot.mkAlgHom R (S.reducedRelation R A) :
      S.MarkedSkeinAlgebra R A →+* _) a) = g a
    rw [RingQuot.mkAlgHom_coe]
    exact RingQuot.lift_mkRingHom_apply g hg0 a
  have hΨ : ∀ (r : R) a, Ψ (r • a) = φ r • Ψ a := fun r a => by
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (S.reducedRelation R A) a
    change Ψ (r • S.toReducedSkeinAlgebra R A a) = φ r • Ψ (S.toReducedSkeinAlgebra R A a)
    rw [← map_smul, hq, hq, hg, hg, hf, flatPart_smul]
  let ι := {c // c ∈ G.reducedColourings}
  let H : ι → F × Fin 3 → ℕ := fun c => (exists_isHug hG c.2.1 c.2.2).choose
  have hH : ∀ c : ι, G.IsHug c.1 (H c) := fun c => (exists_isHug hG c.2.1 c.2.2).choose_spec
  have htop' : ∀ c : ι, ∃ l, e.HasTop (Ψ (cl c.1)) (G.signedExponent c.1 (H c)) l ∧ l ≠ 0 := by
    intro c
    obtain ⟨a, hcl, hne, hle⟩ := htop c.1 c.2 (H c) (hH c)
    refine ⟨_, ⟨rfl, fun y hy => ?_⟩, ?_⟩
    · simp only [e, ← hcl, hq, hg, repr_flatPart, Finsupp.filter_apply] at hy
      obtain ⟨hflat, hne'⟩ := ite_ne_right_iff.1 hy
      exact hle y hne' hflat
    · simp only [e, ← hcl, hq, hg, repr_flatPart]
      rwa [Finsupp.filter_apply_pos _ _ fun k hk => (hH c).corner_signedExponent hG c.2.1 hk]
  choose l hl hl0 using htop'
  refine Algebra.isDomain_and_ore_of_hasTop (e := e) (φ := φ) (Ψ := Ψ) (b := fun c : ι => cl c.1)
    (x := fun c => G.signedExponent c.1 (H c)) hφ hΨ ?_ hl hl0 (fun c c' he => Subtype.ext <|
      (hH c).eq_of_signedExponent_eq hG (hH c') c.2.1 c'.2.1 he)
    (fun c => ∑ k, c.1 k) ?_ 1 (Fintype.card (F × Fin 3)) (fun n => ?_) incl proj hproj
  · rwa [← Function.comp_def cl, Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  · intro c c'
    refine Submodule.span_mono ?_ (hfilt c.1 c.2 c'.1 c'.2)
    rintro _ ⟨d, ⟨hd, hle⟩, rfl⟩
    exact ⟨⟨d, hd⟩, hle, rfl⟩
  · refine ⟨(Fintype.piFinset fun _ : F × Fin 3 => Finset.range (n + 1)).preimage Subtype.val
      Subtype.val_injective.injOn, ?_, fun c hc => ?_⟩
    · refine (Finset.card_le_card_of_injOn Subtype.val (fun c hc => Finset.mem_preimage.1 hc)
        Subtype.val_injective.injOn).trans ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, one_mul]
    · simp only [Finset.mem_preimage, Fintype.mem_piFinset, Finset.mem_range]
      exact fun k => Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hc)

/-- **The reduced algebra from a trace**: if the classes of the colourings span the skein algebra
up to what both maps kill, those with a parallel strand vanish in the reduced algebra, and the tops
of the trace are at the crossing numbers and, on the flat exponents, at the signed exponents, then
every retract of the reduced algebra is a finitely generated Ore domain. -/
theorem finiteType_and_ore_reduced_of_trace (hG : G.HasNoEar) (hφ : Function.Injective φ)
    (hω : ∃ u : Rˣ, (ω : K) ^ 2 = φ u)
    (f : S.MarkedSkeinAlgebra R A →+* G.ChekhovFockAlgebra ω)
    (hf : ∀ (r : R) a, f (r • a) = φ r • f a)
    (hnn : ∀ a y, (BasedQuantumTorus.basis ω G.skewAdjacency).repr (f a) y ≠ 0 →
      G.IsFirstNonneg y)
    (hpar : ∀ α h, S.HasBoundaryParallelArc α → ∀ y,
      (BasedQuantumTorus.basis ω G.skewAdjacency).repr
        (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 → ¬G.IsFlat y)
    (b : (F × Fin 3 → ℕ) → S.MarkedSkeinAlgebra R A)
    (hspan : ∀ a, ∃ a' ∈ Submodule.span R (b '' {c | G.IsCornerData fun k => (c k : ℤ)}),
      f a' = f a ∧ S.toReducedSkeinAlgebra R A a' = S.toReducedSkeinAlgebra R A a)
    (hchain : ∀ c, G.IsCornerData (fun k => (c k : ℤ)) → G.HasBoundaryChain c →
      S.toReducedSkeinAlgebra R A (b c) = 0)
    (hplus : ∀ c, G.IsCornerData (fun k => (c k : ℤ)) →
      (∃ u : Rˣ, (BasedQuantumTorus.basis ω G.skewAdjacency).repr
        (f (b c)) (G.edgeSum fun k => (c k : ℤ)) ^ 2 = φ u) ∧
      ∀ y, (BasedQuantumTorus.basis ω G.skewAdjacency).repr (f (b c)) y ≠ 0 →
        y ≤ G.edgeSum fun k => (c k : ℤ))
    (hsigned : ∀ c ∈ G.reducedColourings, ∀ H, G.IsHug c H →
      (BasedQuantumTorus.basis ω G.skewAdjacency).repr
        (f (b c)) (G.signedExponent c H) ≠ 0 ∧
      ∀ y, (BasedQuantumTorus.basis ω G.skewAdjacency).repr (f (b c)) y ≠ 0 → G.IsFlat y →
        y ≤ G.signedExponent c H)
    (incl : B →ₐ[R] S.ReducedSkeinAlgebra R A) (proj : S.ReducedSkeinAlgebra R A →ₐ[R] B)
    (hproj : proj.comp incl = AlgHom.id R B) :
    Algebra.FiniteType R B ∧ IsDomain B ∧ Nonempty (OreLocalization.OreSet B⁰) ∧
      Nonempty (OreLocalization.OreSet Bᵐᵒᵖ⁰) := by
  classical
  let e := BasedQuantumTorus.basis ω G.skewAdjacency
  have hpow : ∀ z : ℤ, ∃ v : Rˣ, ((ω ^ z : Kˣ) : K) ^ 2 = φ v := fun z => by
    obtain ⟨v, hv⟩ := hω
    refine ⟨v ^ z, ?_⟩
    have h2 : ω ^ 2 = Units.map (φ : R →* K) v := Units.ext (by simpa using hv)
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, h2, ← map_zpow]
    rfl
  let ι := {c : F × Fin 3 → ℕ // G.IsCornerData fun k => (c k : ℤ)}
  let _ : Add ι := ⟨fun c d => ⟨c.1 + d.1, fun h h' heq => by
    simp only [Pi.add_apply, Nat.cast_add]
    linear_combination c.2 h h' heq + d.2 h h' heq⟩⟩
  have htop : ∀ c : ι, ∃ l, e.HasTop (f (b c.1)) (G.edgeSum fun k => (c.1 k : ℤ)) l ∧
      ∃ u : Rˣ, l ^ 2 = φ u := by
    intro c
    obtain ⟨⟨u, hu⟩, hle⟩ := hplus c.1 c.2
    refine ⟨_, ⟨rfl, fun y hy => hle y ?_⟩, u, ?_⟩
    · exact hy
    · exact hu
  choose l hl u hu using htop
  have : Nontrivial R := φ.domain_nontrivial
  have hl0 : ∀ c, l c ≠ 0 := fun c h => by
    have := hu c
    rw [h, zero_pow two_ne_zero] at this
    exact (u c).ne_zero (hφ (this.symm.trans (map_zero φ).symm))
  let x : ι → E → ℤ := fun c => G.edgeSum fun k => (c.1 k : ℤ)
  have hxadd : ∀ c d : ι, x (c + d) = x c + x d := fun c d => by
    rw [← edgeSum_add]
    exact congrArg G.edgeSum (funext fun k => Nat.cast_add (c.1 k) (d.1 k))
  have hstrict : ∀ c d : ι, x c ≤ x d → c ≠ d → ∑ k, c.1 k < ∑ k, d.1 k := fun c d h hne =>
    sum_lt_sum_of_edgeSum_le c.2 d.2 h fun h' => hne (Subtype.ext h')
  have hx : Function.Injective x := fun c d h => by
    by_contra hne
    exact lt_asymm (hstrict c d h.le hne) (hstrict d c h.ge (Ne.symm hne))
  have hrange : ∀ a, ∃ a' ∈ Submodule.span R (Set.range fun c : ι => b c.1),
      f a' = f a ∧ S.toReducedSkeinAlgebra R A a' = S.toReducedSkeinAlgebra R A a := fun a => by
    obtain ⟨a', ha', h⟩ := hspan a
    refine ⟨a', Submodule.span_mono ?_ ha', h⟩
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩
  have hq := RingQuot.mkAlgHom_surjective R (S.reducedRelation R A)
  have hmul : ∀ y z, e y * e z =
      ((ω ^ (y ⬝ᵥ G.skewAdjacency.mulVec z) : Kˣ) : K) • e (y + z) := fun y z => by
    simp only [e, BasedQuantumTorus.basis_apply, BasedQuantumTorus.monomial_mul_monomial]
  -- the classes of products
  have hkeep : ∀ s : Set (F × Fin 3 → ℕ), ∀ a ∈ Submodule.span R (b '' s),
      s ⊆ {c | G.IsCornerData fun k => (c k : ℤ)} →
      S.toReducedSkeinAlgebra R A a ∈ Submodule.span R
        ((S.toReducedSkeinAlgebra R A ∘ b) '' (s ∩ G.reducedColourings)) := by
    intro s a ha hs
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      by_cases h : G.HasBoundaryChain c
      · rw [hchain c (hs hc) h]
        exact zero_mem _
      · exact Submodule.subset_span ⟨c, ⟨hc, hs hc, h⟩, rfl⟩
    | zero => simp
    | add a a' _ _ ha ha' => rw [map_add]; exact add_mem ha ha'
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  have hred : Submodule.span R ((S.toReducedSkeinAlgebra R A ∘ b) '' G.reducedColourings) = ⊤ :=
    top_le_iff.1 fun a _ => by
      obtain ⟨a, rfl⟩ := hq a
      obtain ⟨a', ha', -, hqa⟩ := hspan a
      change S.toReducedSkeinAlgebra R A a ∈ _
      rw [← hqa]
      exact Submodule.span_mono (Set.image_mono Set.inter_subset_right) (hkeep _ a' ha' le_rfl)
  refine ⟨?_, S.isDomain_and_ore_reduced hG hφ f hf hnn hpar (S.toReducedSkeinAlgebra R A ∘ b)
    (fun c hc H hH => ⟨b c, rfl, hsigned c hc H hH⟩) hred (fun c hc c' hc' => ?_) incl proj hproj⟩
  swap
  · obtain ⟨p, hp', hfp, hqp⟩ := hrange (b c * b c')
    rw [Function.comp_apply, Function.comp_apply, ← map_mul, ← hqp]
    refine Submodule.span_mono (Set.image_mono ?_)
      (hkeep {d | G.IsCornerData (fun k => (d k : ℤ)) ∧ ∑ k, d k ≤ ∑ k, c k + ∑ k, c' k} _ ?_
        fun d hd => hd.1)
    · exact fun d hd => ⟨hd.2, hd.1.2⟩
    have hp := Algebra.mem_span_image_of_le hφ hf hl hl0 hx
      (a := p) hp' (z := x ⟨c, hc.1⟩ + x ⟨c', hc'.1⟩) ?_
    · refine Submodule.span_mono ?_ hp
      rintro _ ⟨d, hd, rfl⟩
      refine ⟨d.1, ⟨d.2, ?_⟩, rfl⟩
      rcases eq_or_ne d (⟨c, hc.1⟩ + ⟨c', hc'.1⟩) with rfl | hne
      · exact (Finset.sum_add_distrib (f := c) (g := c')).le
      · exact (hstrict d _ (by rwa [hxadd]) hne).le.trans
          (Finset.sum_add_distrib (f := c) (g := c')).le
    · intro y hy
      rw [hfp, map_mul] at hy
      exact ((hl ⟨c, hc.1⟩).mul hmul (hl ⟨c', hc'.1⟩)).2 y hy
  obtain ⟨P, hP, hdec⟩ := G.exists_finset_colouring_generators
  have : Algebra.FiniteType R (S.ReducedSkeinAlgebra R A) :=
    Algebra.finiteType_of_hasTop_add (e := e) (φ := φ) (Ψ := f) (b := fun c : ι => b c.1)
      (x := x) (S.toReducedSkeinAlgebra R A) hφ hf hl (fun c => ⟨u c, hu c⟩)
      (fun y z => hpow (y ⬝ᵥ G.skewAdjacency.mulVec z)) hmul (fun c => ∑ k, c.1 k) hxadd hstrict
      hrange hq {c | c.1 ∈ G.reducedColourings}
      (fun c hc => hchain c.1 c.2 (by_contra fun h => hc ⟨c.2, h⟩))
      (insert ⟨0, (zero_mem_reducedColourings G).1⟩
        (P.attach.image fun p : {p // p ∈ P} => (⟨p.1, (hP p.1 p.2).2.1⟩ : ι)))
      fun c hc => by
        by_cases h0 : c.1 = 0
        · exact .inl (Finset.mem_insert.2 (.inl (Subtype.ext h0)))
        obtain ⟨g, hg, hgc, hsub⟩ := hdec c.1 hc.1 hc.2 h0
        refine .inr ⟨⟨g, (hP g hg).2.1⟩,
          Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩),
          ⟨c.1 - g, hsub⟩, Subtype.ext (funext fun k => Nat.add_sub_cancel' (hgc k)), ?_⟩
        refine Finset.sum_lt_sum (fun k _ => Nat.sub_le _ _) ?_
        obtain ⟨k, hk⟩ := Function.ne_iff.1 (hP g hg).1
        exact ⟨k, Finset.mem_univ k, Nat.sub_lt
          (lt_of_lt_of_le (Nat.pos_of_ne_zero hk) (hgc k)) (Nat.pos_of_ne_zero hk)⟩
  exact this.of_surjective proj fun a => ⟨incl a, DFunLike.congr_fun hproj a⟩

end Canon.MarkedSurface

end
