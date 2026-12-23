import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureWrithe
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionExistence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionReparam
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabGeneric
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStraightening
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.BiangleValue

/-!
# The biangle value of framed slab bands

The matrix of a generic framed tangle in the slab is the matrix of a code of its front projection
times the curl factor to the power of the turns of its framing. It is the same at both ends of a
framed straight motion, so it depends only on the homotopy class of the slab band.

## Main definitions

* `Canon.QuantumTrace.slabValue`: the matrix of a slab band.
-/

noncomputable section

open Set

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace Tangle

open scoped ContDiff

variable {n m : ℕ} {T : Tangle n m} {γ γ' W W' : T.Component → ℝ → E}

/-- Smooth curves equal on the unit interval, with fields equal there, have the same turns. -/
lemma HasTurns.congr {F : ℤ} (hF : HasTurns γ W F) (hγs : ∀ c, ContDiff ℝ ∞ (γ c))
    (hγ's : ∀ c, ContDiff ℝ ∞ (γ' c)) (hγ : ∀ i, EqOn (γ' (.inl i)) (γ (.inl i)) (Icc 0 1))
    (hW : ∀ i, EqOn (W' (.inl i)) (W (.inl i)) (Icc 0 1)) (hc : ∀ i, γ' (.inr i) = γ (.inr i))
    (hWc : ∀ i, W' (.inr i) = W (.inr i)) : HasTurns γ' W' F := by
  obtain ⟨f, hf, hsum⟩ := hF
  refine ⟨f, fun c => ?_, hsum⟩
  convert hf c using 1
  rcases c with i | i <;> funext t <;> simp only [turnLoop]
  · by_cases ht : Int.fract t ≤ 1 / 2
    · have h2 : 2 * Int.fract t ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [Int.fract_nonneg t], by linarith⟩
      have hu := uniqueDiffOn_Icc_zero_one _ h2
      have hd : deriv (γ' (.inl i)) (2 * Int.fract t) = deriv (γ (.inl i)) (2 * Int.fract t) := by
        rw [← ((hγ's _).differentiable (by simp) _).derivWithin hu,
          ← ((hγs _).differentiable (by simp) _).derivWithin hu]
        exact derivWithin_congr (hγ i) (hγ i h2)
      simp only [ht, if_true, hd, hW i h2]
    · simp only [ht, if_false]
  · rw [hc, hWc]

end Tangle

namespace QuantumTrace

open Tangle VirtualTangleDiagram

variable {n m : ℕ} {R : Type*} [CommRing R] (ω : Rˣ) {T : Tangle n m} {G : T.Motion}
  {W : T.Component → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {η : ℝ} {v : Fin T.numArcs × Fin 2 → ℝ}

/-- Along a framed straight motion between generic tangles the matrices of the codes, times the
curl factor to the powers of the turns, agree. -/
theorem smul_biangleMatrix_eq_of_isFramed (hG : G.IsStraight η v) (hW : G.IsFramed η W)
    {D D' : VirtualTangleDiagram (n + m)}
    (hD : D.IsProjectionOf (G.member (u := 0) ⟨le_rfl, zero_le_one⟩))
    (hD' : D'.IsProjectionOf (G.member (u := 1) ⟨zero_le_one, le_rfl⟩)) {F F' : ℤ}
    (hF : HasTurns (fun c x => G.curve c (0, x)) (fun c x => W c (0, x)) F)
    (hF' : HasTurns (fun c x => G.curve c (1, x)) (fun c x => W c (1, x)) F') :
    ((curlFactor ω ^ F : Rˣ) : R) • biangleMatrix ω D.toUnorientedVirtualTangleDiagram =
      ((curlFactor ω ^ F' : Rˣ) : R) • biangleMatrix ω D'.toUnorientedVirtualTangleDiagram :=
  smul_biangleMatrix_eq_of_moveEquiv ω
    (hD.represents.moveEquiv hD'.represents
      (G.isIsotopic_member ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩))
    (hW.turns_add_writhe_eq hG hD hD' hF hF')

variable {a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
  {p q : (Fin a ⊕ Fin l → ℝ → E) × (Fin a ⊕ Fin l → ℝ → E)}

/-- A straight band homotopic to `p` has the code `D` and the turns `F`. -/
def IsSlabCode (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m)
    (p : (Fin a ⊕ Fin l → ℝ → E) × (Fin a ⊕ Fin l → ℝ → E))
    (x : VirtualTangleDiagram (n + m) × ℤ) : Prop :=
  ∃ (γ W : Fin a ⊕ Fin l → ℝ → E) (h : IsStraightBand e γ W),
    SlabHomotopic e p (γ, W) ∧ x.1.IsProjectionOf h.tangle ∧ HasTurns (T := h.tangle) γ W x.2

/-- Homotopic bands have the same codes. -/
lemma IsSlabCode.of_homotopic {x : VirtualTangleDiagram (n + m) × ℤ} (hpq : SlabHomotopic e p q)
    (hx : IsSlabCode e q x) : IsSlabCode e p x := by
  obtain ⟨γ, W, h, hq, hx⟩ := hx
  exact ⟨γ, W, h, hpq.trans hq, hx⟩

/-- A straight band with generic projection has a code with its own projection and turns. -/
theorem _root_.Canon.IsStraightBand.exists_code {γ W : Fin a ⊕ Fin l → ℝ → E}
    (h : IsStraightBand e γ W) (hg : h.tangle.IsGeneric) :
    ∃ D F, D.IsProjectionOf h.tangle ∧ HasTurns (T := h.tangle) γ W F ∧
      IsSlabCode e (γ, W) (D, F) := by
  obtain ⟨D, hD⟩ := hg.exists_isProjectionOf
  obtain ⟨η, hη, hW⟩ := h.exists_isEndFramed
  have hc : h.tangle.curve = γ := funext fun c => by cases c <;> rfl
  have hA := h.tangle.admits_curve
  rw [hc] at hA
  obtain ⟨F, hF⟩ := hW.exists_hasTurns hη hA fun c t ht =>
    h.frontProjection_deriv_ne_zero hg c (Icc_subset_slabTimes c ht)
  exact ⟨D, F, hD, hF, γ, W, h, SlabHomotopic.refl (p := (γ, W)) h.toIsSlabBand, hD, hF⟩

/-- The field of a straight band with generic projection turns an integral number of times. -/
theorem _root_.Canon.IsStraightBand.exists_hasTurns {γ W : Fin a ⊕ Fin l → ℝ → E}
    (h : IsStraightBand e γ W) (hg : h.tangle.IsGeneric) :
    ∃ F, HasTurns (T := h.tangle) γ W F := by
  obtain ⟨η, hη, hW⟩ := h.exists_isEndFramed
  have hc : h.tangle.curve = γ := funext fun c => by cases c <;> rfl
  have hA := h.tangle.admits_curve
  rw [hc] at hA
  exact hW.exists_hasTurns hη hA fun c t ht =>
    h.frontProjection_deriv_ne_zero hg c (Icc_subset_slabTimes c ht)

/-- A straight band with generic projection has a code. -/
theorem _root_.Canon.IsStraightBand.exists_isSlabCode {γ W : Fin a ⊕ Fin l → ℝ → E}
    (h : IsStraightBand e γ W) (hg : h.tangle.IsGeneric) : ∃ x, IsSlabCode e (γ, W) x := by
  obtain ⟨D, hD⟩ := hg.exists_isProjectionOf
  obtain ⟨F, hF⟩ := h.exists_hasTurns hg
  exact ⟨(D, F), γ, W, h, SlabHomotopic.refl (p := (γ, W)) h.toIsSlabBand, hD, hF⟩

/-- Every slab band has a code. -/
theorem _root_.Canon.IsSlabBand.exists_isSlabCode {γ W : Fin a ⊕ Fin l → ℝ → E}
    (h : IsSlabBand e γ W) : ∃ x, IsSlabCode e (γ, W) x := by
  obtain ⟨γ₁, W₁, h₁, hp⟩ := h.exists_straight
  obtain ⟨γ₂, W₂, h₂, hp', hg⟩ := h₁.exists_generic
  obtain ⟨x, hx⟩ := h₂.exists_isSlabCode hg
  exact ⟨x, hx.of_homotopic (hp.trans hp')⟩

/-- The codes of a slab band give one matrix. -/
theorem IsSlabCode.smul_biangleMatrix_eq {x y : VirtualTangleDiagram (n + m) × ℤ}
    (hx : IsSlabCode e p x) (hy : IsSlabCode e p y) :
    ((curlFactor ω ^ x.2 : Rˣ) : R) • biangleMatrix ω x.1.toUnorientedVirtualTangleDiagram =
      ((curlFactor ω ^ y.2 : Rˣ) : R) • biangleMatrix ω y.1.toUnorientedVirtualTangleDiagram := by
  obtain ⟨γ, W, h, hp, hD, hF⟩ := hx
  obtain ⟨γ', W', h', hp', hD', hF'⟩ := hy
  obtain ⟨G, V, η, v, hG, hV, he⟩ :=
    (hp.symm.trans hp').exists_motion (p := (γ, W)) (q := (γ', W')) h h'
  have hid : ∀ z : E, Canon.mapHeight id z = z := fun z => mapHeight_eq_self z rfl
  have hI := fun i : Fin a => he (.inl i)
  have hC := fun i : Fin l => he (.inr i)
  have hproj : ∀ {T T' : Tangle n m} (D : VirtualTangleDiagram (n + m)) (e₁ : Fin T.numArcs ≃
      Fin T'.numArcs) (e₂ : Fin T.numCircles ≃ Fin T'.numCircles),
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc (e₁ i) t = T.arc i t) →
      (∀ i t, T'.circle (e₂ i) t = T.circle i t) → D.IsProjectionOf T → D.IsProjectionOf T' :=
    fun D e₁ e₂ ha hc hT => hT.of_reparam differentiable_id (by simp) rfl rfl e₁ e₂
      (fun _ => IntervalReparam.id) (fun _ => CircleReparam.shift 0)
      (fun i t ht => (ha i t ht).trans (hid _).symm)
      fun i t => by simpa [CircleReparam.shift, hid] using hc i t
  have hS := fun (u : ℝ) c =>
    (G.contDiff c).comp ((contDiff_const (c := u)).prodMk contDiff_id)
  have hF'' : HasTurns (T := h.tangle) γ' W' y.2 := by
    obtain ⟨f, hf, hsum⟩ := hF'
    exact ⟨f, fun c => by convert hf c using 1; rcases c with i | i <;> rfl, hsum⟩
  exact smul_biangleMatrix_eq_of_isFramed ω hG hV
    (hproj (T := h.tangle) x.1 (Equiv.refl _) (Equiv.refl _) (fun i t ht => (hI i t ht).1.1)
      (fun i t => (hC i t (mem_univ t)).1.1) hD)
    (hproj (T := h'.tangle) y.1 (Equiv.refl _) (Equiv.refl _) (fun i t ht => (hI i t ht).2.1)
      (fun i t => (hC i t (mem_univ t)).2.1) hD')
    (hF.congr h.contDiff (hS 0) (fun i t ht => (hI i t ht).1.1) (fun i t ht => (hI i t ht).1.2)
      (fun i => funext fun t => (hC i t (mem_univ t)).1.1)
      fun i => funext fun t => (hC i t (mem_univ t)).1.2)
    (HasTurns.congr (T := h.tangle) (γ := γ') (W := W') hF'' h'.contDiff (hS 1) (fun i t ht =>
      (hI i t ht).2.1)
      (fun i t ht => (hI i t ht).2.2) (fun i => funext fun t => (hC i t (mem_univ t)).2.1)
      fun i => funext fun t => (hC i t (mem_univ t)).2.2)

open Classical in
/-- The matrix of a slab band: that of a code of a straight band homotopic to it times the curl
factor to the power of its turns. It is zero when there is no such code. -/
def slabValue (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m)
    (p : (Fin a ⊕ Fin l → ℝ → E) × (Fin a ⊕ Fin l → ℝ → E)) :
    Matrix (Fin n → ℤˣ) (Fin m → ℤˣ) R :=
  if h : ∃ x, IsSlabCode e p x then ((curlFactor ω ^ h.choose.2 : Rˣ) : R) •
    biangleMatrix ω h.choose.1.toUnorientedVirtualTangleDiagram else 0

/-- Every code of a slab band gives its matrix. -/
theorem IsSlabCode.slabValue_eq {x : VirtualTangleDiagram (n + m) × ℤ} (hx : IsSlabCode e p x) :
    slabValue ω e p =
      ((curlFactor ω ^ x.2 : Rˣ) : R) • biangleMatrix ω x.1.toUnorientedVirtualTangleDiagram := by
  rw [slabValue, dif_pos ⟨x, hx⟩]
  exact IsSlabCode.smul_biangleMatrix_eq ω (Exists.choose_spec _) hx

/-- The matrix of a slab band is kept by homotopies. -/
theorem slabValue_eq_of_homotopic (h : SlabHomotopic e p q) :
    slabValue ω e p = slabValue ω e q := by
  by_cases hx : ∃ x, IsSlabCode e q x
  · obtain ⟨x, hx⟩ := hx
    rw [(hx.of_homotopic h).slabValue_eq ω, hx.slabValue_eq ω]
  · rw [slabValue, slabValue, dif_neg fun ⟨x, hp⟩ => hx ⟨x, hp.of_homotopic h.symm⟩, dif_neg hx]

/-- The signs at the bottom and at the top of a nonzero value have the same sum. -/
theorem slabValue_eq_zero {s : Fin n → ℤˣ} {t : Fin m → ℤˣ}
    (h : ∑ i, (s i : ℤ) ≠ ∑ j, (t j : ℤ)) : slabValue ω e p s t = 0 := by
  rw [slabValue]
  split_ifs
  · simp [biangleMatrix_eq_zero ω _ h]
  · rfl

end QuantumTrace

end Canon
