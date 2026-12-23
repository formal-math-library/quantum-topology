import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.CylinderStateSum
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The cylinder state sum in arbitrary bases

The value of a flattened sphere is linear in the state of a polygon that occurs once and does not
depend on the states of polygons that do not occur. In a decomposed cylinder each oriented 2-cell
occurs once, so the term of the state sum at given labels is multilinear in the states and dual
states of the 2-cells and may be computed in any bases.
-/

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Canon.TuraevViro

universe w v u t s

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalLinear k C] {κ : Type t} (F : κ → C)

omit [PivotalCategory C] in
/-- Padding by identities is linear. -/
theorem padEnds_linear_comb (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)} (c d : k)
    (f g : endsObject F s ⟶ endsObject F t) :
    padEnds F l r (c • f + d • g) = c • padEnds F l r f + d • padEnds F l r g := by
  simp [padEnds, MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

/-- Turning a state by one step is linear. -/
theorem rotateOne_linear_comb (a : TangleEnd κ) (L : List (TangleEnd κ)) (c d : k)
    (φ ψ : 𝟙_ C ⟶ endsObject F (a :: L)) :
    rotateOne F a L (c • φ + d • ψ) = c • rotateOne F a L φ + d • rotateOne F a L ψ := by
  have key : ∀ {W X Z : C} (f g : 𝟙_ C ⟶ X),
      W ◁ ((c • f + d • g) ▷ Z) = c • (W ◁ (f ▷ Z)) + d • (W ◁ (g ▷ Z)) := fun f g => by
    simp [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  simp only [rotateOne, whiskerLeft_comp, Category.assoc]
  erw [key]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]

/-- Turning a state is linear. -/
theorem rotateStates_linear_comb : ∀ (n : ℕ) (L : List (TangleEnd κ)) (c d : k)
    (φ ψ : 𝟙_ C ⟶ endsObject F L),
    rotateStates F n L (c • φ + d • ψ) = c • rotateStates F n L φ + d • rotateStates F n L ψ
  | 0, L, c, d, φ, ψ => by
    simp only [rotateStates, Preadditive.add_comp, Linear.smul_comp]
  | n + 1, [], c, d, φ, ψ => by
    simp only [rotateStates]
    erw [Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp]
  | n + 1, a :: L, c, d, φ, ψ => by
    simp only [rotateStates]
    erw [rotateOne_linear_comb, rotateStates_linear_comb n, Preadditive.add_comp,
      Linear.smul_comp, Linear.smul_comp]

namespace SphereFlattening

variable {O : Type s} [DecidableEq O] {word : O → List (TangleEnd κ)}

omit [Preadditive C] [MonoidalPreadditive C] [DecidableEq O] in
/-- The value depends only on the states of the polygons that are used. -/
theorem value_congr {x x' : ∀ o, 𝟙_ C ⟶ endsObject F (word o)} :
    ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L),
      (∀ o ∈ N.polygons, x o = x' o) → N.value F x = N.value F x'
  | _, .empty, _ => rfl
  | _, .polygon l r N o n, h => by
    simp only [value]
    rw [value_congr N fun o' ho' => h o' (List.mem_cons_of_mem _ ho'), h o List.mem_cons_self]
  | _, .glue l r a N, h => by
    simp only [value]
    rw [value_congr N h]

/-- The value is linear in the state of a polygon that is used once. -/
theorem value_linear_comb (x : ∀ o, 𝟙_ C ⟶ endsObject F (word o)) (o₀ : O) (c d : k)
    (φ ψ : 𝟙_ C ⟶ endsObject F (word o₀)) :
    ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L), N.polygons.count o₀ = 1 →
      N.value F (Function.update x o₀ (c • φ + d • ψ)) =
        c • N.value F (Function.update x o₀ φ) + d • N.value F (Function.update x o₀ ψ)
  | _, .empty, h => by simp [polygons] at h
  | _, .polygon l r N o n, h => by
    by_cases ho : o = o₀
    · subst ho
      have hN : o ∉ N.polygons := by
        have := h
        simp [polygons] at this
        exact List.count_eq_zero.1 this
      have hc : ∀ χ, N.value F (Function.update x o χ) = N.value F x := fun χ =>
        value_congr F N fun o' ho' => Function.update_of_ne
            (fun e => hN (by rw [← e]; exact ho')) _ _
      simp only [value, hc, Function.update_self, rotateStates_linear_comb]
      erw [padEnds_linear_comb, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul]
    · have hN : N.polygons.count o₀ = 1 := by simpa [polygons, ho] using h
      simp only [value, Function.update_of_ne ho, value_linear_comb x o₀ c d φ ψ N hN,
        Preadditive.add_comp, Linear.smul_comp]
  | _, .glue l r a N, h => by
    simp only [value, value_linear_comb x o₀ c d φ ψ N h, Preadditive.add_comp, Linear.smul_comp]

variable (k) [HasScalarEnd_o k (𝟙_ C)]

/-- The number is linear in the state of a polygon that is used once. -/
theorem number_linear_comb (x : ∀ o, 𝟙_ C ⟶ endsObject F (word o)) (o₀ : O) (c d : k)
    (φ ψ : 𝟙_ C ⟶ endsObject F (word o₀)) (N : SphereFlattening word [])
    (h : N.polygons.count o₀ = 1) :
    N.number F k (Function.update x o₀ (c • φ + d • ψ)) =
      c * N.number F k (Function.update x o₀ φ) + d * N.number F k (Function.update x o₀ ψ) := by
  rw [number, value_linear_comb F x o₀ c d φ ψ N h]
  exact (endScalar_add _ _).trans (congrArg₂ (· + ·) (endScalar_smul _ _) (endScalar_smul _ _))

end SphereFlattening

namespace CylinderStateSum

variable {G G' : PolygonGluing} {E F Cell : Type} [Fintype Cell]
  {inner : F → List (TangleEnd ((E ⊕ G.Edge) ⊕ G'.Edge))}
  {boundary : Cell → SphereFlattening (boundaryWord G G' inner) []}
  (hbd : ∀ o, ∃! c : Σ c : Cell, Fin (boundary c).polygons.length,
    (boundary c.1).polygons[c.2] = o)
  [DecidableEq ((G.Face ⊕ F) ⊕ (F ⊕ G'.Face))] [IsFiniteSemisimpleSpherical k C]
  {G₀ : (E ⊕ G.Edge) ⊕ G'.Edge → C}

include hbd

omit [Fintype Cell] in
/-- An oriented 2-cell is used once by one 3-cell and by no other. -/
theorem exists_count_eq_one (o : (G.Face ⊕ F) ⊕ (F ⊕ G'.Face)) :
    ∃ c, (boundary c).polygons.count o = 1 ∧ ∀ c', c' ≠ c → o ∉ (boundary c').polygons := by
  obtain ⟨⟨c, i⟩, hi, hu⟩ := hbd o
  refine ⟨c, ?_, fun c' hc' hmem => ?_⟩
  · refine le_antisymm ?_ (List.count_pos_iff.2 (hi ▸ List.getElem_mem _))
    by_contra hlt
    obtain ⟨j, hj, hji, hjo⟩ : ∃ j, ∃ hj : j < (boundary c).polygons.length,
        j ≠ i.1 ∧ (boundary c).polygons[j] = o := by
      obtain ⟨j₁, j₂, hlt', h₁, h₂⟩ := List.duplicate_iff_exists_distinct_get.1
        (List.duplicate_iff_two_le_count.2 (Nat.lt_of_not_le hlt))
      by_cases h : j₁.1 = i.1
      · exact ⟨j₂.1, j₂.2, fun e => by omega, h₂.symm⟩
      · exact ⟨j₁.1, j₁.2, h, h₁.symm⟩
    have := hu ⟨c, j, hj⟩ hjo
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
    exact hji (congrArg Fin.val this)
  · obtain ⟨j, hj, hjo⟩ := List.getElem_of_mem hmem
    exact hc' (congrArg Sigma.fst (hu ⟨c', j, hj⟩ hjo))

/-- The product of the numbers of the 3-cells is linear in the state of each oriented 2-cell. -/
theorem prod_number_linear_comb (z : ∀ o, 𝟙_ C ⟶ endsObject G₀ (boundaryWord G G' inner o))
    (o : (G.Face ⊕ F) ⊕ (F ⊕ G'.Face)) (a b : k)
    (φ ψ : 𝟙_ C ⟶ endsObject G₀ (boundaryWord G G' inner o)) :
    ∏ c, (boundary c).number G₀ k (Function.update z o (a • φ + b • ψ)) =
      a * (∏ c, (boundary c).number G₀ k (Function.update z o φ)) +
        b * ∏ c, (boundary c).number G₀ k (Function.update z o ψ) := by
  classical
  obtain ⟨c, hc, hne⟩ := exists_count_eq_one hbd o
  have hconst : ∀ χ, ∏ c' ∈ Finset.univ.erase c,
      (boundary c').number G₀ k (Function.update z o χ) =
        ∏ c' ∈ Finset.univ.erase c, (boundary c').number G₀ k z := fun χ =>
    Finset.prod_congr rfl fun c' hc' => congrArg (endScalar k (X := 𝟙_ C))
      (SphereFlattening.value_congr G₀ _ fun o' ho' =>
        Function.update_of_ne (fun e => hne c' (Finset.ne_of_mem_erase hc')
            (by rw [← e]; exact ho')) _ _)
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), hconst]
  refine (congrArg (· * _) (SphereFlattening.number_linear_comb k G₀ z o a b φ ψ _ hc)).trans ?_
  ring

omit hbd [DecidableEq ((G.Face ⊕ F) ⊕ (F ⊕ G'.Face))] [Preadditive C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] in
/-- A multiple of a rank-one map is linear in its vector. -/
theorem smul_smulRight_comb_right {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (p : k) (f : M →ₗ[k] k) (a b : k) (t u : N) :
    p • f.smulRight (a • t + b • u) = a • (p • f.smulRight t) + b • (p • f.smulRight u) := by
  ext z
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply]
  module

omit hbd [DecidableEq ((G.Face ⊕ F) ⊕ (F ⊕ G'.Face))] [Preadditive C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] in
/-- A multiple of a rank-one map is linear in its functional. -/
theorem smul_smulRight_comb_left {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (p : k) (f g : M →ₗ[k] k) (a b : k) (t : N) :
    p • (a • f + b • g).smulRight t = a • (p • f.smulRight t) + b • (p • g.smulRight t) := by
  ext z
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply]
  module

variable {ι : Type} {J : ι → C} (Y : Empty → DrinfeldCenter C) {l : G.Edge → ι}
  {m : E → ι} {l' : G'.Edge → ι}

omit [DecidableEq ((G.Face ⊕ F) ⊕ (F ⊕ G'.Face))] in
open Classical in
/-- The summand is linear in the state of each 2-cell. -/
theorem summand_linear_comb_state
    (x : ∀ s, 𝟙_ C ⟶ endsObject (label (J := J) l m l') (sides G G' inner s))
    (y : ∀ s, 𝟙_ C ⟶ endsObject (label (J := J) l m l') (reverseEnds (sides G G' inner s)))
    (s : (G.Face ⊕ F) ⊕ G'.Face) (a b : k)
    (φ ψ : 𝟙_ C ⟶ endsObject (label (J := J) l m l') (sides G G' inner s)) :
    summand J inner k Y boundary l m l' (Function.update x s (a • φ + b • ψ)) y =
      a • summand J inner k Y boundary l m l' (Function.update x s φ) y +
        b • summand J inner k Y boundary l m l' (Function.update x s ψ) y := by
  rcases s with (p | f) | p
  on_goal 1 =>
    have hb : ∀ χ, boundaryStates inner (Function.update x (.inl (.inl p)) χ) y =
        Function.update (boundaryStates inner x y) (.inl (.inl p)) χ := by
      intro χ
      funext o
      by_cases h : o = .inl (.inl p)
      · subst h
        erw [Function.update_self]
        exact Function.update_self ..
      · erw [Function.update_of_ne h]
        rcases o with (q | f') | (f' | q) <;>
          first | rfl | exact dif_neg fun e => h (by cases e; rfl)
  on_goal 2 =>
    have hb : ∀ χ, boundaryStates inner (Function.update x (.inl (.inr f)) χ) y =
        Function.update (boundaryStates inner x y) (.inl (.inr f)) χ := by
      intro χ
      funext o
      by_cases h : o = .inl (.inr f)
      · subst h
        erw [Function.update_self]
        exact Function.update_self ..
      · erw [Function.update_of_ne h]
        rcases o with (q | f') | (f' | q) <;>
          first | rfl | exact dif_neg fun e => h (by cases e; rfl)
  on_goal 3 =>
    have hb : ∀ χ, boundaryStates inner (Function.update x (.inr p) χ) y =
        boundaryStates inner x y := by
      intro χ
      funext o
      rcases o with (q | f') | (f' | q) <;> rfl
    have ht : ∀ χ, (fun q => topState inner k Y q (Function.update x (.inr p) χ (.inr q))) =
        Function.update (fun q => topState inner k Y q (x (.inr q))) p
            (topState inner k Y p χ) := by
      intro χ
      funext q
      by_cases h : q = p
      · subst h; simp
      · simp [h]
    simp only [summand, hb, ht, map_add, map_smul, MultilinearMap.map_update_add,
      MultilinearMap.map_update_smul]
    exact smul_smulRight_comb_right _ _ a b _ _
  · have ht : ∀ χ q, Function.update x (.inl (.inl p)) χ (Sum.inr q) = x (Sum.inr q) := fun χ q =>
      dif_neg fun e => by cases e
    simp only [summand, ht, hb]
    erw [prod_number_linear_comb hbd (boundaryStates inner x y) (.inl (.inl p)) a b φ ψ,
      add_smul, mul_smul, mul_smul]
  · have ht : ∀ χ q, Function.update x (.inl (.inr f)) χ (Sum.inr q) = x (Sum.inr q) := fun χ q =>
      dif_neg fun e => by cases e
    simp only [summand, ht, hb]
    erw [prod_number_linear_comb hbd (boundaryStates inner x y) (.inl (.inr f)) a b φ ψ,
      add_smul, mul_smul, mul_smul]

omit [DecidableEq ((G.Face ⊕ F) ⊕ (F ⊕ G'.Face))] in
open Classical in
/-- The summand is linear in the dual state of each 2-cell. -/
theorem summand_linear_comb_dualState
    (x : ∀ s, 𝟙_ C ⟶ endsObject (label (J := J) l m l') (sides G G' inner s))
    (y : ∀ s, 𝟙_ C ⟶ endsObject (label (J := J) l m l') (reverseEnds (sides G G' inner s)))
    (s : (G.Face ⊕ F) ⊕ G'.Face) (a b : k)
    (φ ψ : 𝟙_ C ⟶ endsObject (label (J := J) l m l') (reverseEnds (sides G G' inner s))) :
    summand J inner k Y boundary l m l' x (Function.update y s (a • φ + b • ψ)) =
      a • summand J inner k Y boundary l m l' x (Function.update y s φ) +
        b • summand J inner k Y boundary l m l' x (Function.update y s ψ) := by
  rcases s with (p | f) | p
  on_goal 1 =>
    have hb : ∀ χ, boundaryStates inner x (Function.update y (.inl (.inl p)) χ) =
        boundaryStates inner x y := by
      intro χ
      funext o
      rcases o with (q | f') | (f' | q) <;> rfl
    have hg : ∀ χ, (fun q => ((statePairing (label (J := J) l m l') k
        (sides G G' inner (.inl (.inl q)))).flip (Function.update y (.inl (.inl p)) χ
            (.inl (.inl q)))).comp
          (bottomState inner k Y q)) =
        Function.update (fun q => ((statePairing (label (J := J) l m l') k
          (sides G G' inner (.inl (.inl q)))).flip (y (.inl (.inl q)))).comp
              (bottomState inner k Y q)) p
          (((statePairing (label (J := J) l m l') k (sides G G' inner (.inl (.inl p)))).flip χ).comp
            (bottomState inner k Y p)) := by
      intro χ
      funext q
      by_cases h : q = p
      · subst h; simp
      · simp [h]
    simp only [summand, hb, ← MultilinearMap.compLinearMapMultilinear_apply,
      ← MultilinearMap.compLinearMapₗ_apply, hg, map_add, map_smul, LinearMap.add_comp,
      LinearMap.smul_comp, MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
      LinearMap.add_apply, LinearMap.smul_apply]
    exact smul_smulRight_comb_left _ _ _ a b _
  on_goal 1 =>
    have hb : ∀ χ, boundaryStates inner x (Function.update y (.inl (.inr f)) χ) =
        Function.update (boundaryStates inner x y) (.inr (.inl f)) χ := by
      intro χ
      funext o
      by_cases h : o = .inr (.inl f)
      · subst h
        erw [Function.update_self]
        exact Function.update_self ..
      · erw [Function.update_of_ne h]
        rcases o with (q | f') | (f' | q) <;>
          first | rfl | exact dif_neg fun e => h (by cases e; rfl)
  on_goal 2 =>
    have hb : ∀ χ, boundaryStates inner x (Function.update y (.inr p) χ) =
        Function.update (boundaryStates inner x y) (.inr (.inr p)) χ := by
      intro χ
      funext o
      by_cases h : o = .inr (.inr p)
      · subst h
        erw [Function.update_self]
        exact Function.update_self ..
      · erw [Function.update_of_ne h]
        rcases o with (q | f') | (f' | q) <;>
          first | rfl | exact dif_neg fun e => h (by cases e; rfl)
  · have ht : ∀ χ q, Function.update y (.inl (.inr f)) χ (Sum.inl (Sum.inl q)) =
        y (Sum.inl (Sum.inl q)) := fun χ q => dif_neg fun e => by cases e
    simp only [summand, ht, hb]
    erw [prod_number_linear_comb hbd (boundaryStates inner x y) (.inr (.inl f)) a b φ ψ,
      add_smul, mul_smul, mul_smul]
  · have ht : ∀ χ q, Function.update y (.inr p) χ (Sum.inl (Sum.inl q)) =
        y (Sum.inl (Sum.inl q)) := fun χ q => dif_neg fun e => by cases e
    simp only [summand, ht, hb]
    erw [prod_number_linear_comb hbd (boundaryStates inner x y) (.inr (.inr p)) a b φ ψ,
      add_smul, mul_smul, mul_smul]

omit [DecidableEq ((G.Face ⊕ F) ⊕ (F ⊕ G'.Face))] in
open Classical in
/-- The term at given labels may be computed in any bases of the states of the 2-cells. -/
theorem labelledTerm_eq_sum [Fintype F] {n : (G.Face ⊕ F) ⊕ G'.Face → ℕ}
    (b : ∀ s, Module.Basis (Fin (n s)) k
      (𝟙_ C ⟶ endsObject (label (J := J) l m l') (sides G G' inner s))) :
    labelledTerm J inner k Y boundary l m l' = ∑ j : ∀ s, Fin (n s),
        summand J inner k Y boundary l m l'
      (fun s => b s (j s))
      (fun s => pairingDualBasis (statePairing (label (J := J) l m l') k (sides G G' inner s))
        (statePairing_flip_bijective _ k _) (b s) (j s)) := by
  let Φ : MultilinearMap k (fun s => 𝟙_ C ⟶ endsObject (label (J := J) l m l') (sides G G' inner s))
      (MultilinearMap k
        (fun s => 𝟙_ C ⟶ endsObject (label (J := J) l m l') (reverseEnds (sides G G' inner s)))
        (LabelledStateSpace k J (default : DiscMarking G Empty) Y l →ₗ[k]
          LabelledStateSpace k J (default : DiscMarking G' Empty) Y l')) :=
    { toFun := fun x =>
        { toFun := summand J inner k Y boundary l m l' x
          map_update_add' := fun {d} y s φ ψ => by
            obtain rfl : d = fun a b => instDecidableEqSum a b := Subsingleton.elim _ _
            have h := summand_linear_comb_dualState hbd Y x y s (1 : k) 1 φ ψ
            simp only [one_smul] at h
            exact h
          map_update_smul' := fun {d} y s c φ => by
            obtain rfl : d = fun a b => instDecidableEqSum a b := Subsingleton.elim _ _
            have h := summand_linear_comb_dualState hbd Y x y s c (0 : k) φ φ
            simp only [zero_smul, add_zero] at h
            exact h }
      map_update_add' := fun {d} x s φ ψ => MultilinearMap.ext fun y => by
        obtain rfl : d = fun a b => instDecidableEqSum a b := Subsingleton.elim _ _
        have h := summand_linear_comb_state hbd Y x y s (1 : k) 1 φ ψ
        simp only [one_smul] at h
        exact h
      map_update_smul' := fun {d} x s c φ => MultilinearMap.ext fun y => by
        obtain rfl : d = fun a b => instDecidableEqSum a b := Subsingleton.elim _ _
        have h := summand_linear_comb_state hbd Y x y s c (0 : k) φ φ
        simp only [zero_smul, add_zero] at h
        exact h }
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_)
  have h := pairingContraction_eq_sum
    (fun s => statePairing (label (J := J) l m l') k (sides G G' inner s))
    (fun _ => statePairing_flip_bijective _ k _)
    ((LinearMap.compMultilinearMapₗ k φ).compMultilinearMap Φ) b
  rw [map_sub, sub_eq_zero, labelledTerm, pairingContraction, map_sum, map_sum]
  rw [pairingContraction] at h
  convert h using 2 <;> first | rfl | convert rfl

end CylinderStateSum

end Canon.TuraevViro
