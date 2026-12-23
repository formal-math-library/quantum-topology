import Canon.AlgebraicTopology.TQFT.FactorizationHomology.Skein
import Mathlib.CategoryTheory.Monoidal.Types.Basic


noncomputable section

open Set Topology CategoryTheory MonoidalCategory Limits TopologicalSpace

namespace QT.Witnesses.AlgebraicTopology.TQFT.FactorizationHomology.Skein

variable (X : Type) [TopologicalSpace X] (A : Type) [CommMonoid A]

abbrev Sect (U : Opens X) : Type := {f : X → A // ∀ x, x ∉ U → f x = 1}

def sectFunctor : Opens X ⥤ Type where
  obj U := Sect X A U
  map {U V} h := TypeCat.ofHom fun f =>
    ⟨f.1, fun x hx => f.2 x fun hU => hx (leOfHom h hU)⟩

@[simp] lemma sectFunctor_map_val {U V : Opens X} (h : U ⟶ V) (f : Sect X A U) :
    ((sectFunctor X A).map h f).1 = f.1 := rfl

def mulFun (U V : Opens X) (p : Sect X A U × Sect X A V) : Sect X A (U ⊔ V) :=
  ⟨p.1.1 * p.2.1, fun x hx => by
    have hx' : x ∉ U ∧ x ∉ V := by simpa [Opens.mem_sup] using hx
    simp [p.1.2 x hx'.1, p.2.2 x hx'.2]⟩

def sectMul (U V : Opens X) :
    (sectFunctor X A).obj U ⊗ (sectFunctor X A).obj V ⟶ (sectFunctor X A).obj (U ⊔ V) :=
  TypeCat.ofHom (mulFun X A U V)

def sectUnit : 𝟙_ Type ⟶ (sectFunctor X A).obj ⊥ :=
  TypeCat.ofHom fun _ => ⟨1, fun _ _ => rfl⟩

@[simp] lemma sectUnit_val (u : 𝟙_ Type) : (sectUnit X A u).1 = 1 := rfl

lemma bijective_mulFun (U V : Opens X) (h : Disjoint U V) :
    Function.Bijective (mulFun X A U V) := by
  classical
  have hUV : ∀ x, x ∈ U → x ∉ V := fun x hU hV =>
    Set.disjoint_left.mp (Opens.coe_disjoint.mpr h) hU hV
  constructor
  · rintro ⟨f, g⟩ ⟨f', g'⟩ hfg
    have hv : f.1 * g.1 = f'.1 * g'.1 := congrArg Subtype.val hfg
    have key : ∀ x, f.1 x = f'.1 x ∧ g.1 x = g'.1 x := by
      intro x
      have hx := congrFun hv x
      simp only [Pi.mul_apply] at hx
      by_cases hU : x ∈ U
      · have hV := hUV x hU
        rw [g.2 x hV, g'.2 x hV, mul_one, mul_one] at hx
        exact ⟨hx, by rw [g.2 x hV, g'.2 x hV]⟩
      · rw [f.2 x hU, f'.2 x hU, one_mul, one_mul] at hx
        exact ⟨by rw [f.2 x hU, f'.2 x hU], hx⟩
    exact Prod.ext (Subtype.ext (funext fun x => (key x).1))
      (Subtype.ext (funext fun x => (key x).2))
  · intro k
    refine ⟨(⟨fun x => if x ∈ U then k.1 x else 1, fun x hx => by simp [hx]⟩,
      ⟨fun x => if x ∈ U then 1 else k.1 x, fun x hx => ?_⟩), ?_⟩
    · by_cases hU : x ∈ U
      · simp [hU]
      · simp only [hU, if_false]
        exact k.2 x (by simp [Opens.mem_sup, hU, hx])
    · apply Subtype.ext
      funext x
      change (if x ∈ U then k.1 x else 1) * (if x ∈ U then 1 else k.1 x) = k.1 x
      by_cases hU : x ∈ U <;> simp [hU]

lemma isIso_sectMul (U V : Opens X) (h : Disjoint U V) : IsIso (sectMul X A U V) := by
  rw [isIso_iff_bijective]
  exact bijective_mulFun X A U V h

lemma isIso_sectUnit : IsIso (sectUnit X A) := by
  rw [isIso_iff_bijective]
  refine ⟨fun _ _ _ => rfl, fun f => ⟨PUnit.unit, ?_⟩⟩
  exact Subtype.ext (funext fun x => (f.2 x (fun h => h)).symm)

lemma subsingleton_of_finite_euclidean (n : ℕ) [Finite (EuclideanSpace ℝ (Fin n))] :
    Subsingleton (EuclideanSpace ℝ (Fin n)) := by
  by_contra hs
  rw [not_subsingleton_iff_nontrivial] at hs
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have : Finite ℝ := Finite.of_injective _ (smul_left_injective ℝ hv)
  exact not_finite ℝ

lemma isOpenDisk_point [Finite X] {U : Opens X} (hU : U.IsOpenDisk) :
    Subsingleton U ∧ Nonempty U := by
  obtain ⟨n, ⟨e⟩⟩ := hU
  have : Finite (EuclideanSpace ℝ (Fin n)) := Finite.of_equiv _ e.toEquiv
  have := subsingleton_of_finite_euclidean n
  exact ⟨e.toEquiv.subsingleton, ⟨e.symm 0⟩⟩

lemma eq_of_isOpenDisk [Finite X] {U V : Opens X} (h : U ≤ V) (hU : U.IsOpenDisk)
    (hV : V.IsOpenDisk) : U = V := by
  obtain ⟨-, ⟨u⟩⟩ := isOpenDisk_point X hU
  obtain ⟨hs, -⟩ := isOpenDisk_point X hV
  refine le_antisymm h fun v hv => ?_
  have : (⟨v, hv⟩ : V) = ⟨u.1, h u.2⟩ := Subsingleton.elim _ _
  rw [show v = u.1 from congrArg Subtype.val this]
  exact u.2

lemma exists_eq_of_isWeissCover [Finite X] (U : Opens X) {ι : Type} (V : ι → Opens X)
    (hV : U.IsWeissCover V) : ∃ i, V i = U := by
  obtain ⟨i, hi⟩ := hV.2 (Set.toFinite (U : Set X)).toFinset (by simp)
  exact ⟨i, le_antisymm (hV.1 i) (by simpa using hi)⟩

def weissIsColimit [Finite X] (U : Opens X) {ι : Type} (V : ι → Opens X)
    (hV : U.IsWeissCover V) :
    IsColimit ((sectFunctor X A).mapCocone (U.weissCocone V hV.1)) := by
  have hi := exists_eq_of_isWeissCover X U V hV
  let top : {W : Opens X // ∃ i, W ≤ V i} := ⟨U, hi.choose, hi.choose_spec.ge⟩
  have hle : ∀ j : {W : Opens X // ∃ i, W ≤ V i}, j ≤ top := fun j =>
    j.2.choose_spec.trans (hV.1 _)
  exact
    { desc := fun s => s.ι.app top
      fac := fun s j => by
        rw [← s.w (homOfLE (hle j))]
        rfl
      uniq := fun s m hm => by
        rw [← hm top]
        rfl }

def pointsFactorizationAlgebra [Finite X] : LocallyConstantFactorizationAlgebra X Type where
  toFunctor := sectFunctor X A
  locallyConstant {U V} h hU hV := by
    obtain rfl := eq_of_isOpenDisk X h hU hV
    rw [isIso_iff_bijective]
    exact ⟨fun _ _ e => e, fun f => ⟨f, rfl⟩⟩
  mul U V _ := sectMul X A U V
  isIso_mul U V h := isIso_sectMul X A U V h
  unit := sectUnit X A
  isIso_unit := isIso_sectUnit X A
  mul_naturality _ _ _ := rfl
  mul_assoc U V W _ _ _ _ := by
    ext ⟨⟨f, g⟩, k⟩
    exact Subtype.ext (mul_assoc f.1 g.1 k.1)
  mul_comm U V _ := by
    ext ⟨f, g⟩
    exact Subtype.ext (mul_comm g.1 f.1)
  unit_mul U := by
    ext ⟨u, f⟩
    exact Subtype.ext (one_mul f.1)
  glue U _ V hV := ⟨weissIsColimit X A U V hV⟩

def boolNatFactorizationAlgebra : LocallyConstantFactorizationAlgebra Bool Type :=
  pointsFactorizationAlgebra Bool ℕ

theorem boolNatFactorizationAlgebra_nontrivial :
    Nontrivial (boolNatFactorizationAlgebra.toFunctor.obj ⊤) :=
  ⟨⟨⟨1, fun _ _ => rfl⟩, ⟨fun _ => 2, fun x hx => absurd trivial hx⟩, fun h => by
    have := congrFun (congrArg Subtype.val h) true
    simp at this⟩⟩


end QT.Witnesses.AlgebraicTopology.TQFT.FactorizationHomology.Skein
