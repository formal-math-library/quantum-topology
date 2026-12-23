import Canon.CategoryTheory.Triangulated.Octahedron
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Category.ModuleCat.Abelian

open CategoryTheory Limits Pretriangulated

namespace RT.Witnesses.CategoryTheory.Triangulated.Octahedron

/-- The three vertices of a triangle. -/
inductive Vertex
  | one
  | two
  | three

namespace OfTriangle

section Shift

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- `X⟦k + 1⟧ ≅ X⟦k⟧⟦1⟧`. -/
noncomputable def addIso (k : ℤ) (X : C) : X⟦k + 1⟧ ≅ X⟦k⟧⟦(1 : ℤ)⟧ :=
  (shiftFunctorAdd' C k 1 (k + 1) rfl).app X

/-- `X⟦1⟧⟦k⟧ ⟶ X⟦k⟧⟦1⟧`. -/
noncomputable def commHom (k : ℤ) (X : C) : X⟦(1 : ℤ)⟧⟦k⟧ ⟶ X⟦k⟧⟦(1 : ℤ)⟧ :=
  (shiftFunctorComm C 1 k).hom.app X

@[reassoc]
theorem addIso_hom_naturality (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    f⟦k + 1⟧' ≫ (addIso k Y).hom = (addIso k X).hom ≫ f⟦k⟧'⟦(1 : ℤ)⟧' :=
  (shiftFunctorAdd' C k 1 (k + 1) rfl).hom.naturality f

@[reassoc]
theorem addIso_inv_naturality (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    f⟦k⟧'⟦(1 : ℤ)⟧' ≫ (addIso k Y).inv = (addIso k X).inv ≫ f⟦k + 1⟧' :=
  (shiftFunctorAdd' C k 1 (k + 1) rfl).inv.naturality f

@[reassoc]
theorem commHom_naturality (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    f⟦(1 : ℤ)⟧'⟦k⟧' ≫ commHom k Y = commHom k X ≫ f⟦k⟧'⟦(1 : ℤ)⟧' :=
  (shiftFunctorComm C 1 k).hom.naturality f

theorem commHom_succ (k : ℤ) (X : C) :
    commHom (k + 1) X =
      (addIso k (X⟦(1 : ℤ)⟧)).hom ≫ (commHom k X)⟦(1 : ℤ)⟧' ≫ (addIso k X).inv⟦(1 : ℤ)⟧' := by
  have h := shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app (m₁ := (1 : ℤ))
    (m₂ := k) (m₃ := 1) (X := X)
  rw [shiftFunctorComm_eq_refl, ← shiftFunctorAdd'_eq_shiftFunctorAdd] at h
  rw [← cancel_mono ((addIso k X).hom⟦(1 : ℤ)⟧')]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  simpa [addIso, commHom] using h

end Shift

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] (T : Triangle C)

/-- The vertex of `T` of a given kind. -/
def vobj : Vertex → C
  | .one => T.obj₁
  | .two => T.obj₂
  | .three => T.obj₃

/-- The object `(vertex)⟦k⟧` at the slot `(k, vertex)`. -/
def E (x : ℤ × Vertex) : C := (vobj T x.2)⟦x.1⟧

/-- The next slot. -/
def succ : ℤ × Vertex → ℤ × Vertex
  | (k, .one) => (k, .two)
  | (k, .two) => (k, .three)
  | (k, .three) => (k + 1, .one)

/-- The slot three steps further, `(k + 1, vertex)`. -/
def up (x : ℤ × Vertex) : ℤ × Vertex := (x.1 + 1, x.2)

/-- The map from a slot to the next: the shifted triangle maps. -/
noncomputable def step : ∀ x : ℤ × Vertex, E T x ⟶ E T (succ x)
  | (k, .one) => T.mor₁⟦k⟧'
  | (k, .two) => T.mor₂⟦k⟧'
  | (k, .three) => T.mor₃⟦k⟧' ≫ commHom k T.obj₁ ≫ (addIso k T.obj₁).inv

/-- The isomorphism `E (k + 1, v) ≅ (E (k, v))⟦1⟧`. -/
noncomputable def eX (x : ℤ × Vertex) : E T (up x) ≅ (E T x)⟦(1 : ℤ)⟧ :=
  addIso x.1 (vobj T x.2)

/-- `step`, with its target transported along an equality of slots. -/
noncomputable def dX (x y : ℤ × Vertex) (h : y = succ x) : E T x ⟶ E T y :=
  step T x ≫ eqToHom (by rw [h])

/-- `eX`, with its source transported along an equality of slots. -/
noncomputable def shX (x y : ℤ × Vertex) (h : y = up x) : E T y ≅ (E T x)⟦(1 : ℤ)⟧ :=
  eqToIso (by rw [h]) ≪≫ eX T x

/-- The residue `0, 1, 2` of a vertex. -/
def rk : Vertex → ℤ
  | .one => 0
  | .two => 1
  | .three => 2

/-- The isomorphism `-𝟙`. -/
noncomputable def negIso (X : C) : X ≅ X where
  hom := -𝟙 X
  inv := -𝟙 X

variable {T}

theorem dX_self (x : ℤ × Vertex) (h : succ x = succ x) : dX T x (succ x) h = step T x := by
  simp [dX]

theorem shX_self (x : ℤ × Vertex) (h : up x = up x) : shX T x (up x) h = eX T x := by
  ext; simp [shX]

theorem step_comp_step (hT : T ∈ distTriang C) (x : ℤ × Vertex) :
    step T x ≫ step T (succ x) = 0 := by
  obtain ⟨k, v⟩ := x
  cases v
  · have key : T.mor₁⟦k⟧' ≫ T.mor₂⟦k⟧' = 0 := by
      rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero]
    exact key
  · have key : T.mor₂⟦k⟧' ≫ T.mor₃⟦k⟧' ≫ commHom k T.obj₁ ≫ (addIso k T.obj₁).inv = 0 := by
      rw [← Functor.map_comp_assoc, comp_distTriang_mor_zero₂₃ _ hT, Functor.map_zero,
        zero_comp]
    exact key
  · have key : (T.mor₃⟦k⟧' ≫ commHom k T.obj₁ ≫ (addIso k T.obj₁).inv) ≫
        T.mor₁⟦k + 1⟧' = 0 := by
      rw [Category.assoc, Category.assoc, ← addIso_inv_naturality, ← commHom_naturality_assoc,
        ← Functor.map_comp_assoc, comp_distTriang_mor_zero₃₁ _ hT, Functor.map_zero,
        zero_comp]
    exact key

theorem dX_comp_dX (hT : T ∈ distTriang C) (x y z : ℤ × Vertex) (h₁ : y = succ x)
    (h₂ : z = succ y) : dX T x y h₁ ≫ dX T y z h₂ = 0 := by
  subst h₁ h₂
  simp [dX, step_comp_step hT]

omit [Pretriangulated C] in
theorem step_up_comp_eX (x : ℤ × Vertex) (h : up (succ x) = succ (up x)) :
    dX T (up x) (up (succ x)) h ≫ (eX T (succ x)).hom = (eX T x).hom ≫ (step T x)⟦(1 : ℤ)⟧' := by
  obtain ⟨k, v⟩ := x
  cases v <;> dsimp only [dX, eX, up, succ, step, vobj, E] <;>
    erw [eqToHom_refl, Category.comp_id]
  · exact addIso_hom_naturality k T.mor₁
  · exact addIso_hom_naturality k T.mor₂
  · simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp,
      addIso_hom_naturality_assoc, commHom_succ]

theorem shift_mem (hT : T ∈ distTriang C) (k : ℤ) :
    Triangle.mk (k.negOnePow • T.mor₁⟦k⟧') (k.negOnePow • T.mor₂⟦k⟧')
      (k.negOnePow • T.mor₃⟦k⟧' ≫ commHom k T.obj₁) ∈ distTriang C :=
  Triangle.shift_distinguished T hT k

theorem tri_one (hT : T ∈ distTriang C) (k : ℤ) (hk : Even k) :
    Triangle.mk (T.mor₁⟦k⟧') (T.mor₂⟦k⟧')
      ((T.mor₃⟦k⟧' ≫ commHom k T.obj₁ ≫ (addIso k T.obj₁).inv) ≫ (addIso k T.obj₁).hom) ∈
        distTriang C := by
  have hS := shift_mem hT k
  rw [Int.negOnePow_even k hk, one_smul, one_smul, one_smul] at hS
  refine isomorphic_distinguished _ hS _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · show T.mor₁⟦k⟧' ≫ 𝟙 (T.obj₂⟦k⟧) = 𝟙 (T.obj₁⟦k⟧) ≫ T.mor₁⟦k⟧'
    simp
  · show T.mor₂⟦k⟧' ≫ 𝟙 (T.obj₃⟦k⟧) = 𝟙 (T.obj₂⟦k⟧) ≫ T.mor₂⟦k⟧'
    simp
  · show ((T.mor₃⟦k⟧' ≫ commHom k T.obj₁ ≫ (addIso k T.obj₁).inv) ≫ (addIso k T.obj₁).hom) ≫
      (𝟙 (T.obj₁⟦k⟧))⟦(1 : ℤ)⟧' = 𝟙 (T.obj₃⟦k⟧) ≫ (T.mor₃⟦k⟧' ≫ commHom k T.obj₁)
    simp

theorem tri_two (hT : T ∈ distTriang C) (k : ℤ) (hk : Odd k) :
    Triangle.mk (T.mor₂⟦k⟧') (T.mor₃⟦k⟧' ≫ commHom k T.obj₁ ≫ (addIso k T.obj₁).inv)
      (T.mor₁⟦k + 1⟧' ≫ (addIso k T.obj₂).hom) ∈ distTriang C := by
  have hS := shift_mem hT k
  rw [Int.negOnePow_odd k hk, Units.neg_smul, Units.neg_smul, Units.neg_smul, one_smul,
    one_smul, one_smul] at hS
  refine isomorphic_distinguished _ (rot_of_distTriang _ hS) _
    (Triangle.isoMk _ _ (Iso.refl _) (negIso _) (addIso k T.obj₁) ?_ ?_ ?_)
  · show T.mor₂⟦k⟧' ≫ (-𝟙 (T.obj₃⟦k⟧)) = 𝟙 (T.obj₂⟦k⟧) ≫ (-(T.mor₂⟦k⟧'))
    simp
  · show (T.mor₃⟦k⟧' ≫ commHom k T.obj₁ ≫ (addIso k T.obj₁).inv) ≫ (addIso k T.obj₁).hom =
      (-𝟙 (T.obj₃⟦k⟧)) ≫ (-(T.mor₃⟦k⟧' ≫ commHom k T.obj₁))
    simp
  · show (T.mor₁⟦k + 1⟧' ≫ (addIso k T.obj₂).hom) ≫ (𝟙 (T.obj₂⟦k⟧))⟦(1 : ℤ)⟧' =
      (addIso k T.obj₁).hom ≫ (-((-(T.mor₁⟦k⟧'))⟦(1 : ℤ)⟧'))
    simp [addIso_hom_naturality]

theorem tri_three (hT : T ∈ distTriang C) (k : ℤ) (hk : Even k) :
    Triangle.mk (T.mor₃⟦k⟧' ≫ commHom k T.obj₁ ≫ (addIso k T.obj₁).inv) (T.mor₁⟦k + 1⟧')
      (T.mor₂⟦k + 1⟧' ≫ (addIso k T.obj₃).hom) ∈ distTriang C := by
  have hS := shift_mem hT k
  rw [Int.negOnePow_even k hk, one_smul, one_smul, one_smul] at hS
  refine isomorphic_distinguished _ (rot_of_distTriang _ (rot_of_distTriang _ hS)) _
    (Triangle.isoMk _ _ (Iso.refl _) (addIso k T.obj₁) (addIso k T.obj₂ ≪≫ negIso _)
      ?_ ?_ ?_)
  · show (T.mor₃⟦k⟧' ≫ commHom k T.obj₁ ≫ (addIso k T.obj₁).inv) ≫ (addIso k T.obj₁).hom =
      𝟙 (T.obj₃⟦k⟧) ≫ (T.mor₃⟦k⟧' ≫ commHom k T.obj₁)
    simp
  · show T.mor₁⟦k + 1⟧' ≫ ((addIso k T.obj₂).hom ≫ (-𝟙 (T.obj₂⟦k⟧⟦(1 : ℤ)⟧))) =
      (addIso k T.obj₁).hom ≫ (-(T.mor₁⟦k⟧'⟦(1 : ℤ)⟧'))
    simp [addIso_hom_naturality]
  · show (T.mor₂⟦k + 1⟧' ≫ (addIso k T.obj₃).hom) ≫ (𝟙 (T.obj₃⟦k⟧))⟦(1 : ℤ)⟧' =
      ((addIso k T.obj₂).hom ≫ (-𝟙 (T.obj₂⟦k⟧⟦(1 : ℤ)⟧))) ≫ (-(T.mor₂⟦k⟧'⟦(1 : ℤ)⟧'))
    simp [addIso_hom_naturality]

theorem tri_distinguished (hT : T ∈ distTriang C) (x : ℤ × Vertex)
    (hx : Even (3 * x.1 + rk x.2)) (y z w : ℤ × Vertex) (h₁ : y = succ x) (h₂ : z = succ y)
    (h₃ : w = succ z) (hw : w = up x) :
    Triangle.mk (dX T x y h₁) (dX T y z h₂) (dX T z w h₃ ≫ (shX T x w hw).hom) ∈
      distTriang C := by
  subst h₁ h₂ hw
  obtain ⟨k, v⟩ := x
  rw [dX_self, dX_self, shX_self]
  cases v <;> simp only [rk, Int.even_iff] at hx <;>
    dsimp only [dX, eX, up, succ, step, vobj, E] <;> erw [eqToHom_refl, Category.comp_id]
  · exact tri_one hT k (Int.even_iff.2 (by omega))
  · exact tri_two hT k (Int.odd_iff.2 (by omega))
  · exact tri_three hT k (Int.even_iff.2 (by omega))

/-- The slot of the position `p = 3k + r`. -/
def toPos (p : ℤ) : ℤ × Vertex :=
  (p / 3, if p % 3 = 0 then .one else if p % 3 = 1 then .two else .three)

theorem toPos_succ (p : ℤ) : toPos (p + 1) = succ (toPos p) := by
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · have h₁ : (p + 1) % 3 = 1 := by omega
    have h₂ : (p + 1) / 3 = p / 3 := by omega
    simp [toPos, succ, h, h₁, h₂]
  · have h₁ : (p + 1) % 3 = 2 := by omega
    have h₂ : (p + 1) / 3 = p / 3 := by omega
    simp [toPos, succ, h, h₁, h₂]
  · have h₁ : (p + 1) % 3 = 0 := by omega
    have h₂ : (p + 1) / 3 = p / 3 + 1 := by omega
    simp [toPos, succ, h, h₁, h₂]

theorem toPos_add_three (p : ℤ) : toPos (p + 3) = up (toPos p) := by
  have h₁ : (p + 3) % 3 = p % 3 := by omega
  have h₂ : (p + 3) / 3 = p / 3 + 1 := by omega
  simp [toPos, up, h₁, h₂]

theorem rk_toPos (p : ℤ) : 3 * (toPos p).1 + rk (toPos p).2 = p := by
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h <;>
    simp [toPos, rk, h] <;> omega

variable (T) in
/-- The map between positions `p ≤ q`: the identity, the step for `q = p + 1`, else `0`. -/
noncomputable def M (p q : ℤ) : E T (toPos p) ⟶ E T (toPos q) :=
  if h : p = q then eqToHom (by rw [h])
  else if h' : q = p + 1 then dX T (toPos p) (toPos q) (by rw [h', toPos_succ]) else 0

omit [HasZeroObject C] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] in
theorem M_self (p : ℤ) : M T p p = 𝟙 _ := by simp [M]

omit [HasZeroObject C] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] in
theorem M_succ (p q : ℤ) (h : q = p + 1) :
    M T p q = dX T (toPos p) (toPos q) (by rw [h, toPos_succ]) := by
  rw [M, dif_neg (by omega), dif_pos h]

omit [HasZeroObject C] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] in
theorem M_far (p q : ℤ) (h₁ : p ≠ q) (h₂ : q ≠ p + 1) : M T p q = 0 := by
  rw [M, dif_neg h₁, dif_neg h₂]

theorem M_comp (hT : T ∈ distTriang C) (p q r : ℤ) (hpq : p ≤ q) (hqr : q ≤ r) :
    M T p q ≫ M T q r = M T p r := by
  rcases eq_or_ne p q with rfl | h₁
  · simp [M_self]
  rcases eq_or_ne q r with rfl | h₂
  · simp [M_self]
  by_cases h₃ : q = p + 1
  · by_cases h₄ : r = q + 1
    · rw [M_succ p q h₃, M_succ q r h₄, M_far p r (by omega) (by omega)]
      exact dX_comp_dX hT _ _ _ _ _
    · rw [M_far q r h₂ h₄, comp_zero, M_far p r (by omega) (by omega)]
  · rw [M_far p q h₁ h₃, zero_comp, M_far p r (by omega) (by omega)]

theorem dX_shX (x y x' y' : ℤ × Vertex) (h : y = succ x) (hx : x' = up x) (hy : y' = up y)
    (h' : y' = succ x') :
    dX T x' y' h' ≫ (shX T y y' hy).hom = (shX T x x' hx).hom ≫ (dX T x y h)⟦(1 : ℤ)⟧' := by
  subst h hx hy
  rw [shX_self, shX_self, dX_self]
  exact step_up_comp_eX x h'

theorem M_shift (p q p' q' : ℤ) (hp : p' = p + 3) (hq : q' = q + 3) (hpq : p ≤ q)
    (ep : toPos p' = up (toPos p)) (eq : toPos q' = up (toPos q)) :
    M T p' q' ≫ (shX T (toPos q) (toPos q') eq).hom =
      (shX T (toPos p) (toPos p') ep).hom ≫ (M T p q)⟦(1 : ℤ)⟧' := by
  subst hp hq
  rcases eq_or_ne p q with rfl | h₁
  · simp [M_self]
  by_cases h₂ : q = p + 1
  · rw [M_succ (p + 3) (q + 3) (by omega), M_succ p q h₂]
    exact dX_shX _ _ _ _ _ _ _ _
  · rw [M_far (p + 3) (q + 3) (by omega) (by omega), M_far p q h₁ h₂, zero_comp,
      Functor.map_zero, comp_zero]

theorem M_tri (hT : T ∈ distTriang C) (p q r s : ℤ) (hp : Even p) (hq : q = p + 1)
    (hr : r = p + 2) (hs : s = p + 3) (e : toPos s = up (toPos p)) :
    Triangle.mk (M T p q) (M T q r) (M T r s ≫ (shX T (toPos p) (toPos s) e).hom) ∈
      distTriang C := by
  rw [M_succ p q hq, M_succ q r (by omega), M_succ r s (by omega)]
  exact tri_distinguished hT _ (by rw [rk_toPos]; exact hp) _ _ _ _ _ _ _

open _root_.CategoryTheory.Triangulated IntervalDiagram

/-- The position `a + b - 1` of the interval `[a,b[`. -/
def pos (I : Index 3) : ℤ := I.1.1 + I.1.2 - 1

theorem pos_star (I : Index 3) : pos I.star = pos I + 3 := by
  simp only [pos, Index.star]; push_cast; omega

variable (T) in
/-- The 3-term interval diagram (BBD 1.1.14, `N = 3`) of a distinguished triangle `T`. -/
noncomputable def diagram (hT : T ∈ distTriang C) : IntervalDiagram C 3 where
  obj I := E T (toPos (pos I))
  map I J _ := M T (pos I) (pos J)
  map_id I := M_self _
  map_comp I J K hIJ hJK := M_comp hT _ _ _ (by
    simp only [pos]; have := hIJ.1; have := hIJ.2; omega) (by
    simp only [pos]; have := hJK.1; have := hJK.2; omega)
  map_eq_zero I J hIJ h := M_far _ _ (by
    have := I.2; have := J.2; simp only [pos]; push_cast at *; omega) (by
    have := I.2; have := J.2; simp only [pos]; push_cast at *; omega)
  shiftIso I := shX T (toPos (pos I)) (toPos (pos I.star)) (by rw [pos_star, toPos_add_three])
  shiftIso_comm I J hIJ := M_shift _ _ _ _ (pos_star I) (pos_star J) (by
    simp only [pos]; have := hIJ.1; have := hIJ.2; omega) _ _
  distinguished a b c hab hbc hca := M_tri hT _ _ _ _ ⟨a, by simp only [pos]; push_cast at *; omega⟩
    (by simp only [pos]; push_cast at *; omega) (by simp only [pos]; push_cast at *; omega)
    (by simp only [pos, Index.star]; push_cast at *; omega) _

end OfTriangle

/-- The complex `ℤ` concentrated in degree `0`. -/
noncomputable def intComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- Multiplication by `2` on `intComplex`. -/
noncomputable def two : intComplex ⟶ intComplex := (2 : ℤ) • 𝟙 intComplex

/-- The mapping-cone triangle `ℤ →2 ℤ → cone(2) → ℤ⟦1⟧` in `K(Ab)`. -/
noncomputable def coneTriangle :
    Triangle (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :=
  CochainComplex.mappingCone.triangleh two

/-- The 3-term interval diagram (BBD 1.1.14, `N = 3`) of the mapping-cone triangle of
multiplication by `2` on `ℤ` in the homotopy category `K(Ab)`: `K([0,1[) = ℤ`, `K([0,2[) = ℤ`,
`K([1,2[) = cone(2)`, `K([1,3[) = ℤ⟦1⟧`, …, with all rotations and shifts of the triangle.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.1.14 (Remarque), `N = 3`. -/
noncomputable def K :
    _root_.CategoryTheory.Triangulated.IntervalDiagram
      (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) 3 :=
  OfTriangle.diagram coneTriangle (HomotopyCategory.mappingCone_triangleh_distinguished two)

end RT.Witnesses.CategoryTheory.Triangulated.Octahedron
