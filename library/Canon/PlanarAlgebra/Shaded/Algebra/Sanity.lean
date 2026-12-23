/-
Tests of shaded planar star algebras.
-/
import Canon.PlanarAlgebra.Shaded.Algebra
import Canon.PlanarAlgebra.Shaded.Witnesses.Pair
import Canon.PlanarAlgebra.Shaded.Witnesses.Segment
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests of shaded planar ∗-algebras
-/

namespace ShadedPlanar.Sanity

open scoped ComplexConjugate

theorem scalar_isPlanarAlgebra : IsPlanarAlgebra scalarOperations :=
  scalarOperations_isPlanarStarAlgebra.toIsPlanarAlgebra

theorem scalar_isPlanarStarAlgebra : IsPlanarStarAlgebra scalarOperations :=
  scalarOperations_isPlanarStarAlgebra

theorem pair_isPlanarStarAlgebra : IsPlanarStarAlgebra pairOperations :=
  pairOperations_isPlanarStarAlgebra

/-- Every tangle acting by zero is not a planar algebra. -/
theorem not_isPlanarAlgebra_zero :
    ¬ IsPlanarAlgebra (⟨fun _ _ => (0 : ℂ), fun z => z⟩ : Operations fun _ : Colour => ℂ) :=
  fun h => zero_ne_one (h.act_one (c := (false, 0)) fun _ => (1 : ℂ))

/-- Multiplying by two for each tangle is not compatible with identity tangles. -/
theorem not_isPlanarAlgebra_doubled :
    ¬ IsPlanarAlgebra (⟨fun T x => 2 * scalarOperations.act T x, fun {c} => scalarOperations.star (c := c)⟩ :
      Operations fun _ : Colour => ℂ) := fun h => by
  have := h.act_one (c := (false, 0)) fun _ => (1 : ℂ)
  change 2 * scalarOperations.act (Picture.one (false, 0)) (fun _ => (1 : ℂ)) = 1 at this
  rw [scalarOperations_isPlanarStarAlgebra.act_one] at this
  norm_num at this

/-- A product conjugated by a translation is compatible with gluing, but it is not multilinear. -/
theorem not_isPlanarStarAlgebra_affine :
    ¬ IsPlanarStarAlgebra
      (⟨fun T x => ((discs T.word).map fun i => x i - 1).prod + 1, fun z => (starRingEnd ℂ) z⟩ :
        Operations fun _ : Colour => ℂ) := fun h => by
  obtain ⟨m, hm⟩ := h.multilinear (Picture.mul false 0)
  have h0 := hm fun _ => (0 : ℂ)
  rw [m.map_coord_zero false rfl] at h0
  change (0 : ℂ) = ((discs [Slice.disc 0 false, Slice.disc 0 true]).map fun _ => (0 : ℂ) - 1).prod + 1
    at h0
  simp [discs_cons, discs_nil, Slice.name?] at h0
  norm_num at h0

/-- Conjugation onto the first coordinate respects the product and the unit but is no
involution. -/
theorem not_isPlanarStarAlgebra_folded :
    ¬ IsPlanarStarAlgebra
      (⟨fun T x j => ((discs T.word).map fun i => x i j).prod, fun f _ => (starRingEnd ℂ) (f 0)⟩ :
        Operations fun _ : Colour => Fin 2 → ℂ) := fun h => by
  have := congrFun (h.star_star (c := (false, 0)) ![1, 0]) 1
  simp at this

/-- A linear involution is not allowed. -/
theorem not_isPlanarStarAlgebra_linear :
    ¬ IsPlanarStarAlgebra (⟨scalarOperations.act, fun z => z⟩ : Operations fun _ : Colour => ℂ) :=
  fun h => by
    have := h.star_smul (c := (false, 0)) Complex.I (1 : ℂ)
    simp [Complex.ext_iff] at this
    norm_num at this

theorem scalar_hasLoopValue : HasLoopValue scalarOperations 1 :=
  scalarOperations_hasLoopValue

theorem scalar_not_hasLoopValue_two : ¬ HasLoopValue scalarOperations 2 := fun h => by
  have := h (ι := Empty) (X := Empty.elim) (Y := (true, 0)) (Picture.empty true)
    ⟨[Slice.min 0, Slice.max 0], by decide, List.nodup_nil, nofun⟩ [] [] 0 rfl rfl nofun
  change (1 : ℂ) = 2 * 1 at this
  norm_num at this

theorem isStarHom_id : IsStarHom pairOperations pairOperations fun _ => LinearMap.id :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem isStarHom_proj (j : Fin 2) :
    IsStarHom pairOperations scalarOperations fun _ => LinearMap.proj j :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The composite of two homomorphisms is a homomorphism. -/
theorem isStarHom_comp {P Q R : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    [∀ c, AddCommGroup (Q c)] [∀ c, Module ℂ (Q c)] [∀ c, AddCommGroup (R c)]
    [∀ c, Module ℂ (R c)] {O : Operations P} {O' : Operations Q} {O'' : Operations R}
    {Φ : ∀ c, P c →ₗ[ℂ] Q c} {Ψ : ∀ c, Q c →ₗ[ℂ] R c} (h : IsStarHom O O' Φ)
    (h' : IsStarHom O' O'' Ψ) : IsStarHom O O'' fun c => (Ψ c).comp (Φ c) :=
  ⟨fun T x => by rw [LinearMap.comp_apply, h.1, h'.1]; rfl,
    fun x => by rw [LinearMap.comp_apply, h.2, h'.2]; rfl⟩

/-- A homomorphism keeps the loop value on its image. -/
theorem isStarHom_loop {P Q : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    [∀ c, AddCommGroup (Q c)] [∀ c, Module ℂ (Q c)] {O : Operations P} {O' : Operations Q}
    {Φ : ∀ c, P c →ₗ[ℂ] Q c} (h : IsStarHom O O' Φ) {δ : ℂ} (hO : HasLoopValue O δ) {ι : Type}
    {X : ι → Colour} {Y : Colour} (T T' : Picture X Y) (u v : List (Slice ι)) (p : ℕ)
    (hT' : T'.word = u ++ [Slice.min p, Slice.max p] ++ v) (hT : T.word = u ++ v)
    (x : ∀ i, P (X i)) :
    O'.act T' (fun i => Φ (X i) (x i)) = δ • O'.act T fun i => Φ (X i) (x i) := by
  rw [← h.1, ← h.1, hO T T' u v p hT' hT x, map_smul]

/-- Multiplying the weights by a positive number gives an isomorphic graph planar algebra. -/
theorem isStarHom_rescale {V : Type} [Fintype V] (G : BipartiteMultigraph V) (lam : V → ℝ)
    (hlam : ∀ v, 0 < lam v) {c : ℝ} (hc : 0 < c) :
    IsStarHom (G.planarAlgebra lam hlam)
      (G.planarAlgebra (c • lam) fun v => mul_pos hc (hlam v)) fun _ => LinearMap.id :=
  ⟨fun T x => funext fun l => (congrFun (congrFun (BipartiteMultigraph.planarAlgebra_smul_act (hlam := hlam)
      (hclam := fun v => mul_pos hc (hlam v)) hc.ne' T) x) l).symm, fun _ => rfl⟩

theorem not_isStarHom_zero :
    ¬ IsStarHom scalarOperations scalarOperations fun _ => (0 : ℂ →ₗ[ℂ] ℂ) := fun h => by
  have := h.1 (Picture.empty false) nofun
  change (0 : ℂ) = 1 at this
  exact zero_ne_one this

theorem not_isStarHom_scaled :
    ¬ IsStarHom scalarOperations scalarOperations fun _ => Complex.I • LinearMap.id := fun h => by
  have := h.2 (c := (false, 0)) (1 : ℂ)
  simp [scalarOperations, Complex.ext_iff] at this
  norm_num at this

theorem segment_isPlanarStarAlgebra_two :
    IsPlanarStarAlgebra segmentOperations ∧ HasLoopValue segmentOperations 2 :=
  ⟨segmentOperations_isSubfactor.toIsPlanarStarAlgebra, fun T T' u v p h₁ h₂ x =>
    (segmentOperations_isSubfactor.loop T T' u v p h₁ h₂ x).trans (by norm_num)⟩

/-- The operation of a tangle sees its strings: some planar algebra with non-zero empty diagram
counts two for a closed string. -/
theorem exists_planarAlgebra_loop_two :
    ∃ (P : Colour → Type) (_ : ∀ c, AddCommGroup (P c)) (_ : ∀ c, Module ℂ (P c))
      (O : Operations P), IsPlanarAlgebra O ∧ HasLoopValue O 2 ∧
        O.act (⟨[], rfl, List.nodup_nil, nofun⟩ :
          Picture (Empty.elim : Empty → Colour) (false, 0)) nofun ≠ 0 :=
  ⟨_, _, _, segmentOperations, segment_isPlanarStarAlgebra_two.1.toIsPlanarAlgebra,
    segment_isPlanarStarAlgebra_two.2, segmentOperations_isSubfactor.empty_ne_zero false⟩

/-- Two nested loops count the square of the loop value. -/
theorem nested_loops_act {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} {δ : ℂ} (h : HasLoopValue O δ) :
    O.act (⟨[Slice.min 0, Slice.min 1, Slice.max 1, Slice.max 0], by decide, List.nodup_nil,
      nofun⟩ : Picture (Empty.elim : Empty → Colour) (false, 0)) nofun =
      (δ * δ) • O.act (Picture.empty false) nofun := by
  rw [h (ι := Empty) ⟨[Slice.min 0, Slice.max 0], by decide, List.nodup_nil, nofun⟩ _
      [Slice.min 0] [Slice.max 0] 1 rfl rfl nofun,
    h (ι := Empty) (Picture.empty false) _ [] [] 0 rfl rfl nofun, smul_smul]

/-- The identity does not respect two different involutions. -/
theorem not_isStarHom_other_involution :
    ¬ IsStarHom (⟨fun _ _ => 0, fun z => (starRingEnd ℂ) z⟩ : Operations fun _ : Colour => ℂ)
      (⟨fun _ _ => 0, fun z => z⟩ : Operations fun _ : Colour => ℂ) fun _ => LinearMap.id := fun h => by
  have := h.2 (c := (false, 0)) Complex.I
  simp [Complex.ext_iff] at this
  norm_num at this

/-- Two to the number of minima multiplies by two when a loop is added. -/
theorem hasLoopValue_countMins :
    HasLoopValue (⟨fun T _ => (2 : ℂ) ^ T.word.countP (fun g => g.name?.isNone && g.inp == 0),
      fun z => z⟩ : Operations fun _ : Colour => ℂ) 2 := fun T T' u v p h₁ h₂ x => by
  simp only [h₁, h₂, List.countP_append, List.countP_cons, List.countP_nil]
  simp [Slice.inp, Slice.name?, pow_add]
  ring

/-- A planar algebra without involution is given with any map in its place, for instance zero. -/
theorem exists_operations_star_zero :
    ∃ O : Operations fun _ : Colour => ℂ,
      IsPlanarAlgebra O ∧ ∀ x : ℂ, O.star (c := (false, 0)) x = (0 : ℂ) :=
  ⟨⟨scalarOperations.act, fun _ => 0⟩,
    ⟨scalar_isPlanarAlgebra.multilinear, scalar_isPlanarAlgebra.isotopic,
      fun {c} => scalar_isPlanarAlgebra.act_one (c := c), scalar_isPlanarAlgebra.act_relabel,
      scalar_isPlanarAlgebra.act_glue⟩, fun _ => rfl⟩

/-- Counting minima respects gluing and is multilinear, but straightening a zigzag changes it. -/
theorem not_isPlanarAlgebra_countMins :
    ¬ IsPlanarAlgebra (⟨fun T x => ((discs T.word).map x).prod *
        2 ^ T.word.countP (fun g => g.name?.isNone && g.inp == 0),
      fun z => (starRingEnd ℂ) z⟩ : Operations fun _ : Colour => ℂ) := fun h => by
  have e := h.isotopic (ι := Empty) (X := Empty.elim) (Y := (false, 1))
    (T := ⟨[Slice.min 0, Slice.min 2, Slice.max 1], by decide, List.nodup_nil, nofun⟩)
    (T' := ⟨[Slice.min 0], by decide, List.nodup_nil, nofun⟩)
    (Relation.EqvGen.rel _ _ ⟨[Slice.min 0], [], [Slice.min 2, Slice.max 1], [], rfl, rfl,
      Or.inl ⟨⟨1, Or.inr rfl⟩, rfl⟩⟩) nofun
  simp [discs, Slice.name?, Slice.inp, List.filterMap_cons] at e
  norm_num at e

/-- A weight which is not multiplicative in the discs depends only on the isotopy class, but
gluing is no composition. -/
theorem not_isPlanarAlgebra_countDiscs :
    ¬ IsPlanarAlgebra (⟨fun T x => ((discs T.word).map x).prod *
        2 ^ ((discs T.word).length * ((discs T.word).length - 1)),
      fun z => (starRingEnd ℂ) z⟩ : Operations fun _ : Colour => ℂ) := fun h => by
  have e := h.act_glue (Picture.mul false 0) (fun _ => Picture.mul false 0) fun _ => (1 : ℂ)
  simp [Picture.glue, Picture.mul, glueWord, Slice.map, Slice.shift, Slice.setPos, maxes, discs,
    Slice.name?] at e
  norm_num at e

/-- The adjoint must be compatible with mirror images, also for the arc. -/
theorem not_isPlanarStarAlgebra_signed :
    ¬ IsPlanarStarAlgebra (⟨fun T x => ((discs T.word).map x).prod, fun {c} z => (-1) ^ c.2 * (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ) := fun h => by
  have e := h.act_mirror (ι := Empty) (X := Empty.elim) (Y := (false, 1))
    ⟨[Slice.min 0], by decide, List.nodup_nil, nofun⟩ nofun
  simp [Picture.mirror, mirrorWord, Slice.mirror, discs, Slice.name?, List.filterMap_cons] at e
  norm_num at e

/-- Conjugating the dual numbers, but not the nilpotent part over a unit, respects products and
scalars up to conjugation; it is not additive, so it is no adjoint. -/
theorem not_isPlanarStarAlgebra_nonadditive :
    ¬ IsPlanarStarAlgebra
      (⟨fun T x => ((discs T.word).map x).prod, fun z => TrivSqZeroExt.inl (conj z.fst) +
          TrivSqZeroExt.inr (if z.fst = 0 then conj z.snd else conj z.fst * (z.snd / z.fst))⟩ :
        Operations fun _ : Colour => DualNumber ℂ) := fun h => by
  have e := congrArg TrivSqZeroExt.snd
    (h.star_add (c := (false, 0)) (1 : DualNumber ℂ) (TrivSqZeroExt.inr Complex.I))
  simp at e
  norm_num [Complex.ext_iff] at e

/-- A loop beside an input disc multiplies the value of that disc. -/
theorem loop_beside_disc {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} {δ : ℂ} (h : HasLoopValue O δ) (hO : IsPlanarAlgebra O) (a : P (false, 1)) :
    O.act (⟨[Slice.disc 0 (), Slice.min 1, Slice.max 1], by decide, List.nodup_singleton _,
      fun _ => List.mem_singleton.2 rfl⟩ : Picture (fun _ : Unit => (false, 1)) (false, 1))
        (fun _ => a) = δ • a := by
  rw [h (Picture.one (false, 1)) _ [Slice.disc 0 ()] [] 1 rfl rfl fun _ => a, hO.act_one]

/-- With finite-dimensional spaces, lines for the discs without points, sphericality, positivity
and a positive loop value, a planar ∗-algebra is exactly a subfactor planar algebra. -/
theorem isSubfactor_iff {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} {δ : ℝ} :
    IsSubfactor O δ ↔ IsPlanarStarAlgebra O ∧ HasLoopValue O (δ : ℂ) ∧ 0 < δ ∧
      (∀ c, FiniteDimensional ℂ (P c)) ∧
      (∀ s, O.empty s ≠ 0 ∧ ∀ x : P (s, 0), ∃ c : ℂ, c • O.empty s = x) ∧
      (∀ (s : Bool) (n : ℕ) (x : P (s, n)), O.leftTrace x = O.rightTrace x) ∧
      ∀ (n : ℕ) (x : P (false, n)), x ≠ 0 →
        ∃ r : ℝ, 0 < r ∧ O.rightTrace (O.mul (O.star x) x) = (r : ℂ) :=
  ⟨fun h => ⟨h.toIsPlanarStarAlgebra, h.loop, h.pos_delta, h.finiteDimensional,
      fun s => ⟨h.empty_ne_zero s, h.exists_smul_empty s⟩, h.spherical, h.positive⟩,
    fun h => ⟨h.1, h.2.2.2.1, fun s => (h.2.2.2.2.1 s).1, fun s => (h.2.2.2.2.1 s).2, h.2.2.1,
      h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- A planar ∗-algebra may have more than a line for a disc without points, so the extra conditions
of a subfactor planar algebra are needed. -/
theorem pair_isPlanarStarAlgebra_not_isSubfactor :
    IsPlanarStarAlgebra pairOperations ∧ ¬ IsSubfactor pairOperations 1 := by
  refine ⟨pair_isPlanarStarAlgebra, fun h => ?_⟩
  obtain ⟨c, hc⟩ := h.exists_smul_empty false ![1, 0]
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  rw [Pi.smul_apply, smul_eq_mul] at h0 h1
  change c * 1 = 1 at h0
  change c * 1 = 0 at h1
  exact one_ne_zero (h0.symm.trans h1)

/-- In a planar algebra two boxes without points commute: the tangle in which they lie side by
side is isotopic to its renaming. -/
theorem act_zero_boxes_comm {P : Colour → Type} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} (h : IsPlanarAlgebra O) (s : Bool) (x y : P (s, 0)) :
    ∀ T : Picture (fun _ : Bool => ((s, 0) : Colour)) (s, 0),
      T.word = [Slice.disc 0 false, Slice.disc 0 true] →
        O.act T (fun b => bif b then y else x) = O.act T (fun b => bif b then x else y) := by
  intro T hT
  let e : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have hi : Isotopic (T.relabel e) T := Relation.EqvGen.symm _ _ <| Relation.EqvGen.rel _ _
    ⟨[], [], T.word, (T.relabel e).word, by simp, by simp, Or.inr (Or.inl
      ⟨Slice.disc 0 false, Slice.disc 0 true, 0, hT, by
        simp [Picture.relabel, hT, e, Slice.map, Slice.shift, Slice.setPos, Slice.pos, Slice.inp]⟩)⟩
  rw [← h.act_relabel T e, h.isotopic hi]
  exact congrArg (O.act T) (funext fun b => by cases b <;> rfl)

/-- A tangle with one disc acts linearly. -/
theorem exists_linearMap_act {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} (h : IsPlanarAlgebra O) {c d : Colour}
    (T : Picture (fun _ : Unit => c) d) :
    ∃ L : P c →ₗ[ℂ] P d, ∀ a, L a = O.act T fun _ => a := by
  obtain ⟨f, hf⟩ := h.multilinear T
  exact ⟨f.toLinearMap (fun _ => 0) (), fun a => by
    rw [MultilinearMap.toLinearMap_apply, hf]
    exact congrArg (O.act T) (funext fun i => by simp)⟩

/-- Annular tangles form a category, which acts: the composite of two of them acts as the
composite of their maps, and the identity as the identity. -/
theorem annular_action {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} (h : IsPlanarAlgebra O) {c d e : Colour}
    (T : Picture (fun _ : Unit => d) e) (S : Picture (fun _ : Unit => c) d) (a : P c) :
    O.act (T.glue fun _ => S) (fun _ => a) = O.act T (fun _ => O.act S fun _ => a) ∧
      O.act (Picture.one c) (fun _ => a) = a :=
  ⟨h.act_glue T (fun _ => S) fun _ => a, h.act_one fun _ => a⟩

/-- Two closed tangles side by side act by the product of their values: the operations are
multiplicative on components. -/
theorem act_side_by_side {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} (h : IsPlanarAlgebra O) {s : Bool} {I : Bool → Type}
    {X : ∀ b, I b → Colour} (S : ∀ b, Picture (X b) (s, 0))
    (T : Picture (fun q : Σ b, I b => X q.1 q.2) (s, 0))
    (hT : T.word = (S false).word.map (Slice.map (Sigma.mk false)) ++
      (S true).word.map (Slice.map (Sigma.mk true)))
    (x : ∀ q : Σ b, I b, P (X q.1 q.2)) :
    O.act T x = O.mul (O.act (S false) fun i => x ⟨false, i⟩)
      (O.act (S true) fun i => x ⟨true, i⟩) := by
  have key : T = (Picture.mul s 0).glue S := by
    have hw : T.word = ((Picture.mul s 0).glue S).word := by
      rw [hT]
      simp [Picture.glue, Picture.mul, glueWord, maxes]
      refine congrArg₂ (· ++ ·) ?_ ?_ <;>
      · refine List.map_congr_left fun g _ => ?_
        cases g <;> simp [Slice.map, Slice.shift, Slice.setPos, Slice.pos]
    cases T
    obtain rfl := hw
    rfl
  rw [key, h.act_glue (Picture.mul s 0) S x, Operations.mul]
  exact congrArg _ (funext fun b => by cases b <;> rfl)

/-- The product of the spaces without marked points is commutative. -/
theorem mul_zero_comm {P : Colour → Type} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} (h : IsPlanarAlgebra O) (s : Bool) (x y : P (s, 0)) :
    O.mul x y = O.mul y x :=
  act_zero_boxes_comm h s x y (Picture.mul s 0) rfl

/-- The product of the spaces without marked points is associative. -/
theorem mul_zero_assoc {P : Colour → Type} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} (h : IsPlanarAlgebra O) (s : Bool) (x y z : P (s, 0)) :
    O.mul (O.mul x y) z = O.mul x (O.mul y z) := by
  let I₁ : Bool → Type := fun b => bif b then Unit else Bool
  let I₂ : Bool → Type := fun b => bif b then Bool else Unit
  let S₁ : ∀ b, Picture (fun _ : I₁ b => ((s, 0) : Colour)) (s, 0) := fun b =>
    match b with
    | false => Picture.mul s 0
    | true => Picture.one (s, 0)
  let S₂ : ∀ b, Picture (fun _ : I₂ b => ((s, 0) : Colour)) (s, 0) := fun b =>
    match b with
    | false => Picture.one (s, 0)
    | true => Picture.mul s 0
  let e : (Σ b, I₁ b) ≃ (Σ b, I₂ b) :=
    { toFun := fun
        | ⟨false, false⟩ => ⟨false, ()⟩
        | ⟨false, true⟩ => ⟨true, false⟩
        | ⟨true, _⟩ => ⟨true, true⟩
      invFun := fun
        | ⟨false, _⟩ => ⟨false, false⟩
        | ⟨true, false⟩ => ⟨false, true⟩
        | ⟨true, true⟩ => ⟨true, ()⟩
      left_inv := by rintro ⟨_ | _, _ | _⟩ <;> rfl
      right_inv := by rintro ⟨_ | _, _ | _⟩ <;> rfl }
  let v : (Σ b, I₂ b) → P (s, 0) := fun
    | ⟨false, _⟩ => x
    | ⟨true, false⟩ => y
    | ⟨true, true⟩ => z
  have key : ∀ T T' : Picture (fun _ : Σ b, I₁ b => ((s, 0) : Colour)) (s, 0),
      T.word = T'.word → O.act T = O.act T' := by
    rintro ⟨w, _, _, _⟩ ⟨w', _, _, _⟩ hw
    obtain rfl : w = w' := hw
    rfl
  have h₁ := h.act_glue (Picture.mul s 0) S₁ (fun q => v (e q))
  have h₂ := h.act_glue (Picture.mul s 0) S₂ v
  rw [← h.act_relabel ((Picture.mul s 0).glue S₂) e v,
    key (((Picture.mul s 0).glue S₂).relabel e) ((Picture.mul s 0).glue S₁) rfl, h₁] at h₂
  have l : (fun j => O.act (S₁ j) fun i => v (e ⟨j, i⟩)) =
      fun j => bif j then z else O.mul x y := funext fun j => by
    cases j
    · exact congrArg (O.act _) (funext fun i => by cases i <;> rfl)
    · exact (h.act_one _).trans rfl
  have r : (fun j => O.act (S₂ j) fun i => v ⟨j, i⟩) =
      fun j => bif j then O.mul y z else x := funext fun j => by
    cases j
    · exact (h.act_one _).trans rfl
    · exact congrArg (O.act _) (funext fun i => by cases i <;> rfl)
  rw [l, r] at h₂
  exact h₂

/-! ### The spaces without marked points -/

/-- The spaces without marked points need not be lines: zero spaces, on which every tangle acts by
zero, are a planar algebra. -/
theorem isPlanarAlgebra_zeroSpaces :
    IsPlanarAlgebra (⟨fun _ _ => 0, id⟩ : Operations fun _ : Colour => PUnit) where
  multilinear _ := ⟨0, fun _ => rfl⟩
  isotopic _ _ := rfl
  act_one _ := rfl
  act_relabel _ _ _ := rfl
  act_glue _ _ _ := rfl

/-- The empty diagram is a unit for the product of the spaces without marked points. -/
theorem mul_empty {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} (h : IsPlanarAlgebra O) (s : Bool) (x : P (s, 0)) :
    O.mul x (O.empty s) = x := by
  let I : Bool → Type := fun b => bif b then Empty else Unit
  let X : ∀ b, I b → Colour := fun b =>
    match b with
    | false => fun _ => (s, 0)
    | true => Empty.elim
  let S : ∀ b, Picture (X b) (s, 0) := fun b =>
    match b with
    | false => Picture.one (s, 0)
    | true => Picture.empty s
  let v : ∀ q : Σ b, I b, P (X q.1 q.2) := fun
    | ⟨false, _⟩ => x
    | ⟨true, i⟩ => i.elim
  let e : Unit ≃ Σ b, I b :=
    { toFun := fun _ => ⟨false, ()⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨_ | _, i⟩ <;> [rfl; exact i.elim] }
  have h₁ := h.act_glue (Picture.mul s 0) S v
  rw [← h.act_relabel ((Picture.mul s 0).glue S) e v] at h₁
  have key : ((Picture.mul s 0).glue S).relabel e = Picture.one (s, 0) := by
    simp [Picture.relabel, Picture.glue, Picture.mul, Picture.one, Picture.empty, glueWord, maxes, S,
      e, Slice.map, Slice.shift, Slice.setPos, Slice.pos, X]
  have h₂ := (congrFun (congrArg O.act key) fun _ => x).symm.trans h₁
  rw [h.act_one] at h₂
  refine Eq.trans ?_ h₂.symm
  refine congrArg (O.act (Picture.mul s 0)) (funext fun b => ?_)
  cases b
  · exact (h.act_one fun _ => x).symm
  · exact congrArg (O.act (Picture.empty s)) (funext nofun)

/-- In a planar algebra a space without marked points is a line exactly if it is spanned by its
empty diagram and this is non-zero. -/
theorem finrank_eq_one_iff_empty {P : Colour → Type*} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} (h : IsPlanarAlgebra O) (s : Bool) :
    Module.finrank ℂ (P (s, 0)) = 1 ↔
      O.empty s ≠ 0 ∧ ∀ x : P (s, 0), ∃ c : ℂ, c • O.empty s = x := by
  refine ⟨fun hd => ?_, fun hs => finrank_eq_one _ hs.1 hs.2⟩
  have h0 : O.empty s ≠ 0 := fun h0 => by
    obtain ⟨f, hf⟩ := h.multilinear (Picture.mul s 0)
    have hx (x : P (s, 0)) : x = 0 := by
      rw [← mul_empty h s x, h0]
      exact (hf _).symm.trans (f.map_coord_zero true rfl)
    have : Subsingleton (P (s, 0)) := ⟨fun x y => (hx x).trans (hx y).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at hd
    exact zero_ne_one hd
  exact ⟨h0, (finrank_eq_one_iff_of_nonzero' _ h0).1 hd⟩

/-- A subfactor planar algebra is a planar algebra in Jones's narrower sense as well: its spaces
without marked points are lines, and closed strings of either shading are non-zero. -/
theorem isSubfactor_lines {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) (s : Bool)
    (T : Picture (Empty.elim : Empty → Colour) (s, 0)) (hT : T.word = [Slice.min 0, Slice.max 0]) :
    IsPlanarAlgebra O ∧ Module.finrank ℂ (P (s, 0)) = 1 ∧ O.act T nofun ≠ 0 :=
  ⟨h.toIsPlanarAlgebra,
    (finrank_eq_one_iff_empty h.toIsPlanarAlgebra s).2 ⟨h.empty_ne_zero s, h.exists_smul_empty s⟩, by
    rw [h.loop (Picture.empty s) T [] [] 0 hT rfl]
    exact smul_ne_zero (Complex.ofReal_ne_zero.2 h.pos_delta.ne') (h.empty_ne_zero s)⟩

end ShadedPlanar.Sanity
