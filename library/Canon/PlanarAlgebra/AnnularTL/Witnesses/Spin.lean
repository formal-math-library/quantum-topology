import Canon.PlanarAlgebra.AnnularTL.Representation
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The spin representations of annular categories

With `d` colours, the space of a circle with `n` points is spanned by the colourings of the
points, and a diagram takes a colouring of the inner circle to the sum of the colourings of the
outer one that are constant along its curves, each closed curve counting `d`. Gluing sums over
the colourings of the middle circle, of which there are `d` for each closed curve, so the loop
value is `d`. These are the annular actions of the planar algebras of tensors; they serve as
examples in the tests.
-/

namespace AnnularTL.Witnesses

open Winding Sum

variable {d : ℕ}

/-- The colouring `h` is constant along the curves of the pairing `σ`. -/
def Keeps {W : Type*} (σ : W → W × ℤ) (h : W → Fin d) : Prop :=
  ∀ x, h (σ x).1 = h x

/-- The colourings that are constant along the curves of `σ`, take equal colours at the points
glued by `l` and are prescribed elsewhere. -/
abbrev Colouring {W : Type*} [DecidableEq W] (σ : W → W × ℤ) (l : List (W × W))
    (c : W → Fin d) : Type _ :=
  {k : W → Fin d // Keeps σ k ∧ (∀ a ∈ l, k a.1 = k a.2) ∧ ∀ x, x ∉ ends l → k x = c x}

/-- The number of colourings of glued pairings: `d` for each closed curve that is formed. -/
theorem card_colouring {W : Type*} [Fintype W] [DecidableEq W] (l : List (W × W))
    {σ : W → W × ℤ} {S : Set W} (hσ : IsPartial σ S) (hl : (ends l).Nodup)
    (hS : ∀ x ∈ ends l, x ∉ S) (c : W → Fin d) :
    ((∀ x, x ∉ ends l → c ((glueList (σ, 0, 0) l).1 x).1 = c x) →
      Nat.card (Colouring σ l c) =
        d ^ ((glueList (σ, 0, 0) l).2.1 + (glueList (σ, 0, 0) l).2.2)) ∧
    ((¬ ∀ x, x ∉ ends l → c ((glueList (σ, 0, 0) l).1 x).1 = c x) →
      IsEmpty (Colouring σ l c)) := by
  induction l generalizing σ S with
  | nil =>
    refine ⟨fun h => ?_, fun h => ⟨fun k => h fun x _ => ?_⟩⟩
    · have hc : Keeps σ c := fun x => h x (by simp [ends])
      have hu : ∀ k : Colouring σ [] c, k.1 = c := fun k => funext fun x => k.2.2.2 x (by simp [ends])
      have hs : Subsingleton (Colouring σ [] c) := ⟨fun k k' => Subtype.ext ((hu k).trans (hu k').symm)⟩
      have hn : Nonempty (Colouring σ [] c) := ⟨⟨c, hc, by simp, fun _ _ => rfl⟩⟩
      simp [glueList, Nat.card_unique]
    · have hu : k.1 = c := funext fun x => k.2.2.2 x (by simp [ends])
      exact hu ▸ k.2.1 x
  | cons a l ih =>
    obtain ⟨y, y'⟩ := a
    simp only [ends_cons, List.nodup_cons, List.mem_cons, not_or, forall_eq_or_imp] at hl hS
    obtain ⟨⟨hne, hyl⟩, hyl', hl'⟩ := hl
    obtain ⟨hyS, hyS', hlS⟩ := hS
    have hσ' := hσ.glueArc hyS hyS' hne
    have hlS' : ∀ x ∈ ends l, x ∉ insert y (insert y' S) := fun x hx => by
      simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => hyl (e ▸ hx), fun e => hyl' (e ▸ hx), hlS x hx⟩
    have IH := ih hσ' hl' hlS'
    have hfix := hσ'.glueList hl' hlS' 0 0
    rw [glueList_cons, glueStep_counts_add]
    simp only [zero_add]
    rw [glueList_counts_add]
    simp only [glueStep]
    have hcond : (∀ x, x ∉ ends ((y, y') :: l) →
        c ((glueList (glueArc σ y y', 0, 0) l).1 x).1 = c x) ↔
        ∀ x, x ∉ ends l → c ((glueList (glueArc σ y y', 0, 0) l).1 x).1 = c x := by
      refine ⟨fun h x hx => ?_, fun h x hx => h x fun h' => hx (by simp [ends_cons, h'])⟩
      by_cases hxy : x = y ∨ x = y'
      · rw [(hfix.fixed x).2 (Or.inl (by rcases hxy with rfl | rfl <;> simp))]
      · exact h x (by simp [ends_cons, hx, not_or.1 hxy])
    rw [hcond]
    have s₀ := hσ.symm
    have f₀ := hσ.fixed
    have hy : (σ y).1 ≠ y := fun h => hyS ((f₀ y).1 h)
    have hy' : (σ y').1 ≠ y' := fun h => hyS' ((f₀ y').1 h)
    -- the colouring of the rest that a colouring gives
    let to' : Colouring σ ((y, y') :: l) c → Colouring (glueArc σ y y') l c := fun k =>
      ⟨fun x => if x = y ∨ x = y' then c x else k.1 x, by
        obtain ⟨k, hk, hkl, hkc⟩ := k
        have e : k y = k y' := hkl (y, y') (List.mem_cons_self ..)
        refine ⟨fun z => ?_, fun b hb => ?_, fun x hx => ?_⟩
        · have h1 := s₀ z
          have h2 := s₀ y
          have h3 := s₀ y'
          have h4 := hk z
          have h5 := hk y
          have h6 := hk y'
          simp only [glueArc]
          grind
        · have m1 : b.1 ∈ ends l := List.mem_flatMap.2 ⟨b, hb, by simp⟩
          have m2 : b.2 ∈ ends l := List.mem_flatMap.2 ⟨b, hb, by simp⟩
          show (if b.1 = y ∨ b.1 = y' then c b.1 else k b.1) =
            if b.2 = y ∨ b.2 = y' then c b.2 else k b.2
          rw [if_neg (not_or.2 ⟨fun (e : b.1 = y) => hyl (e ▸ m1),
              fun (e : b.1 = y') => hyl' (e ▸ m1)⟩),
              if_neg (not_or.2 ⟨fun (e : b.2 = y) => hyl (e ▸ m2),
              fun (e : b.2 = y') => hyl' (e ▸ m2)⟩)]
          exact hkl b (List.mem_cons_of_mem _ hb)
        · show (if x = y ∨ x = y' then c x else k x) = c x
          split
          · rfl
          · rename_i h
            exact hkc x (by simp [ends_cons, hx, not_or.1 h])⟩
    -- the colourings of the whole over one colouring of the rest
    let from' : (i : Fin d) → Colouring (glueArc σ y y') l c →
        Colouring σ ((y, y') :: l) c := fun i k =>
      ⟨fun x => if x = y ∨ x = y' then (if (σ y).1 = y' then i else k.1 (σ y).1) else k.1 x, by
        obtain ⟨k, hk, hkl, hkc⟩ := k
        have e := hk (σ y).1
        refine ⟨fun z => ?_, fun b hb => ?_, fun x hx => ?_⟩
        · have h1 := s₀ z
          have h2 := s₀ y
          have h3 := s₀ y'
          have h4 := hk z
          simp only [glueArc] at e h4
          grind
        · rcases List.mem_cons.1 hb with rfl | hb
          · simp
          · have m1 : b.1 ∈ ends l := List.mem_flatMap.2 ⟨b, hb, by simp⟩
            have m2 : b.2 ∈ ends l := List.mem_flatMap.2 ⟨b, hb, by simp⟩
            have := hkl b hb
            simp only
            rw [if_neg (not_or.2 ⟨fun (e : b.1 = y) => hyl (e ▸ m1),
              fun (e : b.1 = y') => hyl' (e ▸ m1)⟩),
              if_neg (not_or.2 ⟨fun (e : b.2 = y) => hyl (e ▸ m2),
              fun (e : b.2 = y') => hyl' (e ▸ m2)⟩)]
            exact this
        · simp only [ends_cons, List.mem_cons, not_or] at hx
          simp only
          rw [if_neg (by simp [hx])]
          exact hkc x hx.2.2⟩
    have hto : ∀ i k, to' (from' i k) = k := fun i k => by
      refine Subtype.ext (funext fun x => ?_)
      show (if x = y ∨ x = y' then c x else
        if x = y ∨ x = y' then _ else k.1 x) = k.1 x
      split
      · rename_i h
        exact (k.2.2.2 x (by rcases h with rfl | rfl <;> assumption)).symm
      · rfl
    have hfrom : ∀ k i, ((σ y).1 = y' → i = k.1 y) → from' i (to' k) = k := fun k i hi => by
      refine Subtype.ext (funext fun x => ?_)
      have h1 := k.2.1 y
      have h2 := k.2.2.1 (y, y') (List.mem_cons_self ..)
      have h3 := s₀ y
      show (if x = y ∨ x = y' then (if (σ y).1 = y' then i else
        if (σ y).1 = y ∨ (σ y).1 = y' then c (σ y).1 else k.1 (σ y).1) else
        if x = y ∨ x = y' then c x else k.1 x) = k.1 x
      grind
    refine ⟨fun h => ?_, fun h => ⟨fun k => (IH.2 h).false (to' k)⟩⟩
    by_cases hclose : (σ y).1 = y'
    · let e : Colouring σ ((y, y') :: l) c ≃ Colouring (glueArc σ y y') l c × Fin d :=
        { toFun := fun k => (to' k, k.1 y)
          invFun := fun q => from' q.2 q.1
          left_inv := fun k => hfrom k _ fun _ => rfl
          right_inv := fun q => Prod.ext (hto _ _) (by
            show (if y = y ∨ y = y' then (if (σ y).1 = y' then q.2 else _) else _) = q.2
            simp [hclose]) }
      rw [Nat.card_congr e, Nat.card_prod, IH.1 h, Nat.card_fin, if_pos hclose]
      split_ifs <;> simp [pow_add, pow_succ] <;> ring
    · let e : Colouring σ ((y, y') :: l) c ≃ Colouring (glueArc σ y y') l c :=
        { toFun := to'
          invFun := fun k => from' (c y) k
          left_inv := fun k => hfrom k _ fun h => absurd h hclose
          right_inv := fun k => hto _ k }
      rw [Nat.card_congr e, IH.1 h, if_neg hclose]
      simp

variable [NeZero d] {n p s : ℕ}

/-- The matrix of a diagram in the spin representation. -/
noncomputable def spinMatrix (d : ℕ) (D : Diagram n p) :
    Matrix (Fin p → Fin d) (Fin n → Fin d) ℂ :=
  open Classical in
  fun g f => if Keeps (wind D) (Sum.elim f g) then (d : ℂ) ^ D.loops else 0

/-- A colouring of two glued annuli is one of the outer circles and one of the middle one. -/
def middleEquiv (E : Diagram p s) (D : Diagram n p) (f : Fin n → Fin d) (g : Fin s → Fin d) :
    {h : Fin p → Fin d // Keeps (wind D) (Sum.elim f h) ∧ Keeps (wind E) (Sum.elim h g)} ≃
      Colouring (joinArcs (wind D) (wind E)) (midPairs n p s)
        (Sum.elim (Sum.elim f 0) (Sum.elim 0 g)) where
  toFun h := ⟨Sum.elim (Sum.elim f h.1) (Sum.elim h.1 g), by
    refine ⟨?_, fun a ha => ?_, fun x hx => ?_⟩
    · rintro (x | x)
      · exact h.2.1 x
      · exact h.2.2 x
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      rfl
    · rw [mem_ends_midPairs] at hx
      rcases x with (x | x) | (x | x)
      · rfl
      · exact absurd ⟨x, Or.inl rfl⟩ hx
      · exact absurd ⟨x, Or.inr rfl⟩ hx
      · rfl⟩
  invFun k := ⟨fun j => k.1 (inl (inr j)), by
    obtain ⟨k, hk, hm, hc⟩ := k
    have hmid : ∀ j, k (inl (inr j)) = k (inr (inl j)) := fun j =>
      hm (inl (inr j), inr (inl j)) (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
    have hD : ∀ x, k (inl x) = Sum.elim f (fun j => k (inl (inr j))) x := by
      rintro (x | x)
      · exact hc (inl (inl x)) (by rw [mem_ends_midPairs]; simp)
      · rfl
    have hE : ∀ x, k (inr x) = Sum.elim (fun j => k (inl (inr j))) g x := by
      rintro (x | x)
      · exact (hmid x).symm
      · exact hc (inr (inr x)) (by rw [mem_ends_midPairs]; simp)
    constructor <;> intro x
    · rw [← hD, ← hD]; exact hk (inl x)
    · rw [← hE, ← hE]; exact hk (inr x)⟩
  left_inv _ := rfl
  right_inv k := by
    obtain ⟨k, hk, hm, hc⟩ := k
    refine Subtype.ext (funext fun x => ?_)
    rcases x with (x | x) | (x | x)
    · exact (hc (inl (inl x)) (by rw [mem_ends_midPairs]; simp)).symm
    · rfl
    · exact hm (inl (inr x), inr (inl x)) (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩)
    · exact (hc (inr (inr x)) (by rw [mem_ends_midPairs]; simp)).symm

/-- The number of middle colourings of two glued annuli. -/
theorem card_middle (E : Diagram p s) (D : Diagram n p) (f : Fin n → Fin d) (g : Fin s → Fin d) :
    (Keeps (wind (E.comp D)) (Sum.elim f g) →
      Nat.card {h : Fin p → Fin d //
          Keeps (wind D) (Sum.elim f h) ∧ Keeps (wind E) (Sum.elim h g)} =
        d ^ (Gluing.contractibleCircles E D + Gluing.essentialCircles E D)) ∧
    (¬ Keeps (wind (E.comp D)) (Sum.elim f g) →
      ∀ h : Fin p → Fin d, ¬ (Keeps (wind D) (Sum.elim f h) ∧ Keeps (wind E) (Sum.elim h g))) := by
  have hc := card_colouring (midPairs n p s)
    (isPartial_joinArcs (isPartial_wind D) (isPartial_wind E)) nodup_ends_midPairs
    (fun x _ => by simp) (Sum.elim (Sum.elim f 0) (Sum.elim 0 g) : _ → Fin d)
  have hiff : (∀ x, x ∉ ends (midPairs n p s) →
      (Sum.elim (Sum.elim f 0) (Sum.elim 0 g) : _ → Fin d)
          ((glueList (joinArcs (wind D) (wind E), 0, 0) (midPairs n p s)).1 x).1 =
        Sum.elim (Sum.elim f 0) (Sum.elim 0 g) x) ↔
      Keeps (wind (E.comp D)) (Sum.elim f g) := by
    have e : ∀ y : Fin n ⊕ Fin s,
        (Sum.elim (Sum.elim f 0) (Sum.elim 0 g) : _ → Fin d)
          (Sum.map (inl (β := Fin p)) (inr (α := Fin p)) y) = Sum.elim f g y := by
      rintro (y | y) <;> rfl
    rw [wind_comp]
    constructor
    · intro h y
      have := h (Sum.map inl inr y) (by
        rw [mem_ends_midPairs, mem_middle_iff]; exact fun h => h y rfl)
      rw [glue_spec (isPartial_wind D) (isPartial_wind E), pushArc] at this
      rwa [e, e] at this
    · intro h x hx
      rw [mem_ends_midPairs, mem_middle_iff] at hx
      push Not at hx
      obtain ⟨y, rfl⟩ := hx
      rw [glue_spec (isPartial_wind D) (isPartial_wind E), pushArc, e, e]
      exact h y
  have hcirc := circles_eq E D
  constructor
  · intro h
    rw [Nat.card_congr (middleEquiv E D f g), hc.1 (hiff.2 h)]
    have h' : (glueList (joinArcs (wind D) (wind E), 0, 0) (midPairs n p s)).2 =
      (Gluing.contractibleCircles E D, Gluing.essentialCircles E D) := hcirc
    rw [h']
  · intro h m hm
    exact (hc.2 (mt hiff.1 h)).false (middleEquiv E D f g ⟨m, hm⟩)

/-- Gluing multiplies the matrices, each erased circle counting `d`. -/
theorem spinMatrix_comp (E : Diagram p s) (D : Diagram n p) :
    spinMatrix d E * spinMatrix d D = (d : ℂ) ^ E.circles D • spinMatrix d (E.comp D) := by
  classical
  ext g f
  have hc := card_middle E D f g
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, spinMatrix]
  have hterm : ∀ h : Fin p → Fin d,
      (if Keeps (wind E) (Sum.elim h g) then (d : ℂ) ^ E.loops else 0) *
        (if Keeps (wind D) (Sum.elim f h) then (d : ℂ) ^ D.loops else 0) =
      if Keeps (wind D) (Sum.elim f h) ∧ Keeps (wind E) (Sum.elim h g) then
        (d : ℂ) ^ (E.loops + D.loops) else 0 := fun h => by
    by_cases h₁ : Keeps (wind E) (Sum.elim h g) <;>
      by_cases h₂ : Keeps (wind D) (Sum.elim f h) <;> simp [h₁, h₂, pow_add]
  rw [Finset.sum_congr rfl fun h _ => hterm h, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  by_cases h : Keeps (wind (E.comp D)) (Sum.elim f g)
  · rw [if_pos h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hc.1 h]
    show _ = (d : ℂ) ^ Gluing.contractibleCircles E D *
      (d : ℂ) ^ (D.loops + E.loops + Gluing.essentialCircles E D)
    push_cast
    ring
  · rw [if_neg h, Finset.filter_false_of_mem fun m _ => hc.2 h m]
    simp

/-- The matrix of the radial diagram is the identity. -/
theorem spinMatrix_id (n : ℕ) : spinMatrix d (Diagram.id n) = 1 := by
  classical
  ext g f
  have h : Keeps (wind (Diagram.id n)) (Sum.elim f g) ↔ g = f := by
    constructor
    · exact fun h => funext fun i => h (inl i)
    · rintro rfl (i | i) <;> rfl
  simp only [spinMatrix, h, Matrix.one_apply]
  simp [Diagram.id]

/-- The reflected diagram has the adjoint matrix. -/
theorem spinMatrix_adjoint (D : Diagram n p) :
    spinMatrix d D.adjoint = (spinMatrix d D).conjTranspose := by
  classical
  ext f g
  have h : Keeps (wind D.adjoint) (Sum.elim g f) ↔ Keeps (wind D) (Sum.elim f g) := by
    have e : ∀ x, Sum.elim g f x = Sum.elim f g x.swap := by rintro (x | x) <;> rfl
    constructor <;> intro h x
    · have h' := h x.swap
      rw [wind_adjoint] at h'
      simp only [flipped, pushArc, Sum.swap_swap, e] at h'
      exact h'
    · rw [wind_adjoint]
      simp only [flipped, pushArc, e, Sum.swap_swap]
      exact h x.swap
  simp only [spinMatrix, Matrix.conjTranspose_apply, h]
  split_ifs <;> simp [Diagram.adjoint]

/-- Whole turns of the inner circle keep the matrix. -/
theorem spinMatrix_twist (c : ℤ) (D : Diagram n p) :
    spinMatrix d (D.twist c) = spinMatrix d D := by
  classical
  ext g f
  have h : Keeps (wind (D.twist c)) (Sum.elim f g) ↔ Keeps (wind D) (Sum.elim f g) := by
    rw [wind_twist]; exact Iff.rfl
  simp only [spinMatrix, h]
  rfl

/-- The spin representation with `d` colours, at loop value `d`. -/
noncomputable def spinRep {X : Type} (size : X → ℕ)
    (Admissible : ∀ x y, Diagram (size x) (size y) → Prop)
    (d : ℕ) [NeZero d] :
    HilbertRep.{0} size Admissible (d : ℝ) where
  space x := EuclideanSpace ℂ (Fin (size x) → Fin d)
  map D := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (spinMatrix d D.1))
  map_eq_of_looselyEquivalent D D' h := by
    obtain ⟨c, hc⟩ := h
    rw [← hc, spinMatrix_twist]
  map_id x _ := by
    rw [spinMatrix_id]
    ext v
    simp [Matrix.toEuclideanLin_apply]
  map_comp E D _ := by
    have h := spinMatrix_comp (d := d) E.1 D.1
    ext1 v
    show Matrix.toEuclideanLin (spinMatrix d E.1) (Matrix.toEuclideanLin (spinMatrix d D.1) v) =
      ((d : ℝ) : ℂ) ^ E.1.circles D.1 • Matrix.toEuclideanLin (spinMatrix d (E.1.comp D.1)) v
    rw [Complex.ofReal_natCast, ← LinearMap.smul_apply, ← map_smul, ← h]
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
  inner_map D _ v w := by
    show inner ℂ (Matrix.toEuclideanLin (spinMatrix d D.1) v) w =
      inner ℂ v (Matrix.toEuclideanLin (spinMatrix d D.1.adjoint) w)
    rw [spinMatrix_adjoint, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right]

end AnnularTL.Witnesses
