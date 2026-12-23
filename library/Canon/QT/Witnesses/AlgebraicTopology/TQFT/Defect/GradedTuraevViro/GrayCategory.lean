import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.GrayCategory
import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.GrayCategory.CubeDiagrams
import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.GrayCategory.Sanity
import Mathlib.LinearAlgebra.Multilinear.Basic


open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.GrayCategory


structure EndB (k : Type) : Type

structure EndHom (k : Type) : Type where
  toFun : Bool → Bool

section
variable (k : Type) [Field k]

instance endHomCategory : Category (EndHom k) where
  Hom _ _ := k
  id _ := (1 : k)
  comp a b := (a * b : k)
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

@[simp] theorem end_comp_eq {X Y Z : EndHom k} (a : X ⟶ Y) (b : Y ⟶ Z) :
    a ≫ b = (a * b : k) := rfl

@[simp] theorem end_id_eq (X : EndHom k) : 𝟙 X = (1 : k) := rfl

instance endBicategory : Bicategory (EndB k) where
  Hom _ _ := EndHom k
  id _ := ⟨id⟩
  comp f g := ⟨g.toFun ∘ f.toFun⟩
  homCategory _ _ := endHomCategory k
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; simp
  comp_whiskerLeft := by intros; simp
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; simp
  whiskerRight_comp := by intros; simp
  whisker_assoc := by intros; simp
  whisker_exchange := by intros; simp [mul_comm]
  pentagon := by intros; simp
  triangle := by intros; simp

instance : Strict (EndB k) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance (f g : EndB k) : Preadditive (f ⟶ g) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ _ _ _ := add_mul _ _ _
  comp_add _ _ _ _ _ _ := mul_add _ _ _

instance (f g : EndB k) : Linear k (f ⟶ g) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ _ _ _ := mul_assoc _ _ _
  comp_smul _ _ _ _ _ _ := mul_left_comm _ _ _

@[simp] theorem end_comp_eq' {a b : EndB k} {X Y Z : a ⟶ b} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    φ ≫ ψ = (φ * ψ : k) := rfl

@[simp] theorem end_id_eq' {a b : EndB k} (X : a ⟶ b) : 𝟙 X = (1 : k) := rfl

@[simp] theorem end_whiskerLeft {a b c : EndB k} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ◁ η = η := rfl

@[simp] theorem end_whiskerRight {a b c : EndB k} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    η ▷ h = η := rfl

@[simp] theorem end_associator_hom {a b c d : EndB k} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom = (1 : k) := rfl

@[simp] theorem end_associator_inv {a b c d : EndB k} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv = (1 : k) := rfl

@[simp] theorem end_leftUnitor_hom {a b : EndB k} (f : a ⟶ b) : (λ_ f).hom = (1 : k) := rfl

@[simp] theorem end_leftUnitor_inv {a b : EndB k} (f : a ⟶ b) : (λ_ f).inv = (1 : k) := rfl

@[simp] theorem end_rightUnitor_hom {a b : EndB k} (f : a ⟶ b) : (ρ_ f).hom = (1 : k) := rfl

@[simp] theorem end_rightUnitor_inv {a b : EndB k} (f : a ⟶ b) : (ρ_ f).inv = (1 : k) := rfl

@[simp] theorem end_eqToHom {a b : EndB k} {X Y : a ⟶ b} (h : X = Y) : eqToHom h = (1 : k) := by
  cases h; rfl

def oneIso {a b : EndB k} (X Y : a ⟶ b) : X ≅ Y where
  hom := (1 : k)
  inv := (1 : k)
  hom_inv_id := mul_one (1 : k)
  inv_hom_id := mul_one (1 : k)

@[simp] theorem oneIso_hom {a b : EndB k} (X Y : a ⟶ b) : (oneIso k X Y).hom = (1 : k) := rfl

@[simp] theorem oneIso_inv {a b : EndB k} (X Y : a ⟶ b) : (oneIso k X Y).inv = (1 : k) := rfl

def endMul : EndB k × EndB k ⥤ᵖ EndB k where
  obj _ := ⟨⟩
  map f := (⟨f.2.toFun ∘ f.1.toFun⟩ : EndHom k)
  map₂ η := (η.1 * η.2 : k)
  mapId _ := oneIso k _ _
  mapComp _ _ := oneIso k _ _
  map₂_id := by intros; exact mul_one _
  map₂_comp := by intros; exact mul_mul_mul_comm _ _ _ _
  map₂_whisker_left := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_whisker_right := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_associator := by intros; simp
  map₂_left_unitor := by intros; simp
  map₂_right_unitor := by intros; simp

@[simp] theorem endMul_map₂ {x y : EndB k × EndB k} {f g : x ⟶ y} (η : f ⟶ g) :
    (endMul k).map₂ η = (η.1 * η.2 : k) := rfl

@[simp] theorem endMul_mapId_hom (x : EndB k × EndB k) : ((endMul k).mapId x).hom = (1 : k) :=
  rfl

@[simp] theorem endMul_mapId_inv (x : EndB k × EndB k) : ((endMul k).mapId x).inv = (1 : k) :=
  rfl

@[simp] theorem endMul_mapComp_hom {x y z : EndB k × EndB k} (f : x ⟶ y) (g : y ⟶ z) :
    ((endMul k).mapComp f g).hom = (1 : k) := rfl

@[simp] theorem endMul_mapComp_inv {x y z : EndB k × EndB k} (f : x ⟶ y) (g : y ⟶ z) :
    ((endMul k).mapComp f g).inv = (1 : k) := rfl

end

theorem pseudofunctor_ext_of_heq {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    {F G : B ⥤ᵖ C} (h : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hId : ∀ a, HEq (F.mapId a) (G.mapId a))
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  obtain ⟨F, Fid, Fcomp⟩ := F
  obtain ⟨G, Gid, Gcomp⟩ := G
  subst h
  have e₁ : @Fid = @Gid := funext fun a => eq_of_heq (hId a)
  have e₂ : @Fcomp = @Gcomp := by
    funext a b c f g
    exact eq_of_heq (hComp f g)
  subst e₁ e₂
  rfl

theorem end_iso_heq {k : Type} [Field k] {a b : EndB k} {X X' Y Y' : a ⟶ b} (hX : X = X')
    (hY : Y = Y') (e : X ≅ Y) (e' : X' ≅ Y') (h : (e.hom : k) = e'.hom) : HEq e e' := by
  subst hX hY
  exact heq_of_eq (Iso.ext h)

section
variable {A B C D : Type*} [Bicategory A] [Bicategory B] [Bicategory C] [Bicategory D]
  (F : A ⥤ᵖ C) (G : B ⥤ᵖ D)

@[simp] theorem pfProd_mapId_hom_fst (X : A × B) :
    ((F.prod G).mapId X).hom.1 = (F.mapId X.1).hom := rfl
@[simp] theorem pfProd_mapId_hom_snd (X : A × B) :
    ((F.prod G).mapId X).hom.2 = (G.mapId X.2).hom := rfl
@[simp] theorem pfProd_mapComp_hom_fst {X Y Z : A × B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((F.prod G).mapComp f g).hom.1 = (F.mapComp f.1 g.1).hom := rfl
@[simp] theorem pfProd_mapComp_hom_snd {X Y Z : A × B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((F.prod G).mapComp f g).hom.2 = (G.mapComp f.2 g.2).hom := rfl
@[simp] theorem pfProd_map₂_fst {X Y : A × B} {f g : X ⟶ Y} (η : f ⟶ g) :
    ((F.prod G).map₂ η).1 = F.map₂ η.1 := rfl
@[simp] theorem pfProd_map₂_snd {X Y : A × B} {f g : X ⟶ Y} (η : f ⟶ g) :
    ((F.prod G).map₂ η).2 = G.map₂ η.2 := rfl

@[simp] theorem prodAssociator_mapId_hom (x : (A × B) × C) :
    ((Bicategory.Prod.reassoc A B C).toPseudofunctor.mapId x).hom = 𝟙 _ := rfl

@[simp] theorem prodAssociator_mapComp_hom {x y z : (A × B) × C} (f : x ⟶ y) (g : y ⟶ z) :
    ((Bicategory.Prod.reassoc A B C).toPseudofunctor.mapComp f g).hom = 𝟙 _ := rfl
end

@[simp] theorem end_map₂_id {k : Type} [Field k] {B : Type*} [Bicategory B] (F : B ⥤ᵖ EndB k)
    {a b : B} (f : a ⟶ b) : F.map₂ (𝟙 f) = (1 : k) :=
  F.map₂_id f

theorem mul_eq_one' {k : Type} [Field k] {a b : k} (ha : a = 1) (hb : b = 1) : a * b = 1 := by
  rw [ha, hb, mul_one]

theorem eq_one_one (k : Type) [Field k] (a b : k) (ha : a = 1) (hb : b = 1) : a = b :=
  ha.trans hb.symm

theorem end_pf_eq {k : Type} [Field k] {B : Type*} [Bicategory B] (F G : B ⥤ᵖ EndB k)
    (h₁ : ∀ {a b : B} (f : a ⟶ b), F.map f = G.map f)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : k) = G.map₂ η)
    (hId : ∀ a, ((F.mapId a).hom : k) = (G.mapId a).hom)
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : k) = (G.mapComp f g).hom) : F = G := by
  have hP : F.toPrelaxFunctor = G.toPrelaxFunctor := by
    rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, _, _⟩
    rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, _, _⟩
    have h0 : Fo = Go := funext fun _ => rfl
    subst h0
    have h1' : @Fm = @Gm := by funext a b f; exact h₁ f
    subst h1'
    have h3 : @Fm₂ = @Gm₂ := by funext a b f g η; exact h₂ η
    subst h3
    rfl
  exact pseudofunctor_ext_of_heq hP
    (fun a => end_iso_heq (h₁ (𝟙 a)) rfl _ _ (hId a))
    (fun f g => end_iso_heq (h₁ (f ≫ g)) (by rw [h₁ f, h₁ g]) _ _ (hComp f g))


section
variable (k : Type) [Field k]

abbrev endGray : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := EndB k
  id _ := ⟨⟩
  comp _ _ _ := endMul k
  comp_isCubical _ _ _ :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  id_comp _ _ := end_pf_eq _ _ (fun _ => rfl) (fun _ => one_mul _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
  comp_id _ _ := end_pf_eq _ _ (fun _ => rfl) (fun _ => mul_one _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
  assoc _ _ _ _ := end_pf_eq _ _ (fun _ => rfl) (fun _ => mul_assoc _ _ _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_))
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_))

end

abbrev endGrayQ : GrayCategory.{0, 0, 0, 0} := endGray ℚ

theorem not_comm_const :
    (fun b => (fun _ : Bool => true) (!b)) ≠ fun b => !((fun _ : Bool => true) b) :=
  fun h => by simpa using congrFun h true


def notCell : (⟨⟩ : EndB ℚ) ⟶ ⟨⟩ := ⟨not⟩

def trueCell : (⟨⟩ : EndB ℚ) ⟶ ⟨⟩ := ⟨fun _ => true⟩

def cubeNotTrue : CategoryTheory.GrayCategory.Cube endGrayQ where
  a := PUnit.unit
  b := PUnit.unit
  f := ⟨⟩
  g := ⟨⟩
  bottom := notCell
  top := trueCell

theorem cubeNotTrue_bottom_ne_top :
    (cubeNotTrue.bottom : EndHom ℚ).toFun ≠ (cubeNotTrue.top : EndHom ℚ).toFun :=
  fun h => by simpa [cubeNotTrue, notCell, trueCell] using congrFun h true


def scalarDiagrams : CategoryTheory.GrayCategory.CubeDiagrams.{0, 0, 0, 0, 0} endGrayQ where
  Diagram _ _ := ℚ
  id _ := (1 : ℚ)
  insert Γ _ Δ := (Γ * Δ : ℚ)
  perm Γ _ := Γ
  id_insert Δ := heq_of_eq (one_mul (Δ : ℚ))
  insert_id Γ _ := heq_of_eq (mul_one (Γ : ℚ))
  insert_assoc Γ _ Δ _ Θ _ _ Θ' hΘ := heq_of_eq (by
    have h : (Θ' : ℚ) = Θ := eq_of_heq hΘ
    change (Γ * Δ * Θ' : ℚ) = Γ * (Δ * Θ)
    rw [h, mul_assoc])
  insert_comm Γ _ _ _ Δ Θ _ _ Δ' hΔ _ _ Θ' hΘ := heq_of_eq (by
    have h₁ : (Δ' : ℚ) = Δ := eq_of_heq hΔ
    have h₂ : (Θ' : ℚ) = Θ := eq_of_heq hΘ
    change (Γ * Θ * Δ' : ℚ) = Γ * Δ * Θ'
    rw [h₁, h₂, mul_right_comm])
  perm_one _ := HEq.rfl
  perm_mul _ _ _ _ _ := HEq.rfl
  insert_perm _ _ _ _ _ _ _ := HEq.rfl
  perm_insert Γ _ _ _ _ Δ Δ' hΔ _ _ _ := heq_of_eq (by
    have h : (Δ : ℚ) = Δ' := eq_of_heq hΔ
    change (Γ * Δ : ℚ) = Γ * Δ'
    rw [h])

theorem scalarDiagrams_insert_two_three :
    (scalarDiagrams.insert (L := [cubeNotTrue]) (M := [cubeNotTrue]) (X := cubeNotTrue)
      (3 : ℚ) ⟨0, Nat.one_pos⟩ (2 : ℚ) : ℚ) = (6 : ℚ) := by
  change (3 : ℚ) * 2 = 6
  norm_num


theorem prod_insert_reindex {n m len : ℕ} (i : ℕ) (hi : i < n) (hlen : len = i + m + (n - (i + 1)))
    (φ : Fin len → ℚ) (χ : Fin m → ℚ) (ψ : Fin n → ℚ) (c : ℚ)
    (hχ : ∀ (a : Fin len) (b : Fin m), (a : ℕ) = i + b → φ a = χ b)
    (hψ : ∀ (a : Fin n) (a' : Fin len), (a : ℕ) < i → (a' : ℕ) = a → φ a' = ψ a)
    (hψ' : ∀ (a : Fin n) (a' : Fin len), i < (a : ℕ) → (a' : ℕ) + 1 = a + m → φ a' = ψ a)
    (hψi : ψ ⟨i, hi⟩ = c * ∏ b, χ b) :
    c * ∏ a, φ a = ∏ a, ψ a := by
  obtain ⟨r, rfl⟩ : ∃ r, n = i + 1 + r := ⟨n - (i + 1), by omega⟩
  have hlen' : len = i + m + r := by omega
  subst hlen'
  set F : ℕ → ℚ := fun a => if h : a < i + m + r then φ ⟨a, h⟩ else 1 with hF
  set X : ℕ → ℚ := fun a => if h : a < m then χ ⟨a, h⟩ else 1 with hX
  set P : ℕ → ℚ := fun a => if h : a < i + 1 + r then ψ ⟨a, h⟩ else 1 with hP
  have eφ : ∏ a, φ a = ∏ a ∈ Finset.range (i + m + r), F a := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun a _ => by simp [F, a.2]
  have eχ : ∏ b, χ b = ∏ a ∈ Finset.range m, X a := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun a _ => by simp [X, a.2]
  have eψ : ∏ a, ψ a = ∏ a ∈ Finset.range (i + 1 + r), P a := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun a _ => by simp [P, a.2]
  have e₁ : ∏ x ∈ Finset.range i, F x = ∏ x ∈ Finset.range i, P x :=
    Finset.prod_congr rfl fun x hx => by
      have hx : x < i := Finset.mem_range.mp hx
      simp only [F, P, dif_pos (show x < i + m + r by omega),
        dif_pos (show x < i + 1 + r by omega)]
      exact hψ ⟨x, by omega⟩ ⟨x, by omega⟩ hx rfl
  have e₂ : ∏ x ∈ Finset.range m, F (i + x) = ∏ x ∈ Finset.range m, X x :=
    Finset.prod_congr rfl fun x hx => by
      have hx : x < m := Finset.mem_range.mp hx
      simp only [F, X, dif_pos (show i + x < i + m + r by omega), dif_pos hx]
      exact hχ ⟨i + x, by omega⟩ ⟨x, hx⟩ rfl
  have e₃ : ∏ x ∈ Finset.range r, F (i + m + x) = ∏ x ∈ Finset.range r, P (i + 1 + x) :=
    Finset.prod_congr rfl fun x hx => by
      have hx : x < r := Finset.mem_range.mp hx
      simp only [F, P, dif_pos (show i + m + x < i + m + r by omega),
        dif_pos (show i + 1 + x < i + 1 + r by omega)]
      exact hψ' ⟨i + 1 + x, by omega⟩ ⟨i + m + x, by omega⟩ (show i < i + 1 + x by omega)
        (show i + m + x + 1 = i + 1 + x + m by omega)
  have e₄ : P i = c * ∏ x ∈ Finset.range m, X x := by
    simp only [P, dif_pos (show i < i + 1 + r by omega)]
    rw [hψi, eχ]
  rw [eφ, eψ, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
    Finset.prod_range_succ, e₁, e₂, e₃, e₄]
  ring

def scalarEvaluation : CategoryTheory.GrayCategory.CubeEvaluation endGrayQ ℚ scalarDiagrams where
  eval {L} {_} Γ := (show ℚ from Γ) • MultilinearMap.mkPiAlgebra ℚ (Fin L.length) ℚ
  eval_id X φ := by
    change (1 : ℚ) • (∏ i : Fin 1, (φ i : ℚ)) = φ 0
    simp
  eval_insert {L} {M} {_} Γ i Δ φ χ ψ hχ hψ hψ' hψi := by
    change ((show ℚ from Γ) * (show ℚ from Δ)) • (∏ a, (φ a : ℚ)) =
      (show ℚ from Γ) • ∏ a, (ψ a : ℚ)
    have hψi' : (ψ i : ℚ) = (show ℚ from Δ) * ∏ b, (χ b : ℚ) := hψi
    rw [smul_eq_mul, smul_eq_mul, mul_assoc]
    congr 1
    exact prod_insert_reindex (n := L.length)
      (len := (L.take i ++ M ++ L.drop (i + 1)).length)
      i i.2 (by simp; omega) (fun a => (φ a : ℚ)) (fun b => (χ b : ℚ)) (fun a => (ψ a : ℚ))
      (show ℚ from Δ)
      (fun a b h => eq_of_heq (hχ a b h)) (fun a a' h h' => eq_of_heq (hψ a a' h h'))
      (fun a a' h h' => eq_of_heq (hψ' a a' h h')) hψi'
  eval_perm {L} {_} Γ σ φ ψ hψ := by
    change (show ℚ from Γ) • (∏ a, (φ a : ℚ)) = (show ℚ from Γ) • ∏ a, (ψ a : ℚ)
    congr 1
    have hlen : (List.ofFn (L.get ∘ σ)).length = L.length := List.length_ofFn
    refine (Fintype.prod_equiv (finCongr hlen) (fun a => (φ a : ℚ))
      (fun c => (ψ (σ c) : ℚ)) fun a => ?_).trans (Equiv.prod_comp σ fun c => (ψ c : ℚ))
    exact eq_of_heq (hψ a (σ (finCongr hlen a)) (finCongr hlen a) rfl rfl)

theorem scalarEvaluation_eval_injective {L : List (CategoryTheory.GrayCategory.Cube endGrayQ)}
    {X : CategoryTheory.GrayCategory.Cube endGrayQ} :
    Function.Injective fun Γ : scalarDiagrams.Diagram L X => scalarEvaluation.eval Γ := by
  intro Γ Δ h
  have h1 := congrArg (fun F => F fun _ => (1 : ℚ)) h
  change (show ℚ from Γ) * ∏ _ : Fin L.length, (1 : ℚ) =
    (show ℚ from Δ) * ∏ _ : Fin L.length, (1 : ℚ) at h1
  rw [Finset.prod_const_one] at h1
  exact (mul_one (show ℚ from Γ)).symm.trans (h1.trans (mul_one (show ℚ from Δ)))


abbrev VertexCol : Type := {p : ZMod 4 × ZMod 4 // p.1.val % 2 = 1 ∧ p.2.val % 2 = 1}

def vertexColData : GradedTuraevViro.ColData (ZMod 4) ℚ where
  Col := VertexCol
  src p := [p.1.1]
  tgt p := [p.1.2]
  space p := ModuleCat.of ℚ (Fin (if p.1.1 = p.1.2 then 1 else 0) → ℚ)

theorem card_vertexCol : Nat.card vertexColData.Col = 4 := by
  change Nat.card VertexCol = 4
  rw [Nat.card_eq_fintype_card]
  decide

theorem finrank_vertexColData_one_one :
    Module.finrank ℚ (vertexColData.space ⟨(1, 1), by decide, by decide⟩) = 1 := by
  change Module.finrank ℚ (Fin (if (1 : ZMod 4) = 1 then 1 else 0) → ℚ) = 1
  rw [if_pos rfl, Module.finrank_fin_fun]

theorem finrank_vertexColData_one_three :
    Module.finrank ℚ (vertexColData.space ⟨(1, 3), by decide, by decide⟩) = 0 := by
  change Module.finrank ℚ (Fin (if (1 : ZMod 4) = 3 then 1 else 0) → ℚ) = 0
  rw [if_neg (by decide), Module.finrank_fin_fun]



structure PtB (k : Type) : Type

structure PtHom (k : Type) : Type

section
variable (k : Type) [Field k]

instance ptHomCategory : Category (PtHom k) where
  Hom _ _ := k
  id _ := (1 : k)
  comp a b := (a * b : k)
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

instance ptBicategory : Bicategory (PtB k) where
  Hom _ _ := PtHom k
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := ptHomCategory k
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  comp_whiskerLeft := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  whiskerRight_comp := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  whisker_assoc := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  whisker_exchange := by intros; exact mul_comm _ _
  pentagon := by intros; simp
  triangle := by intros; simp

instance : Strict (PtB k) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance (f g : PtB k) : Preadditive (f ⟶ g) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ _ _ _ := add_mul _ _ _
  comp_add _ _ _ _ _ _ := mul_add _ _ _

instance (f g : PtB k) : Linear k (f ⟶ g) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ _ _ _ := mul_assoc _ _ _
  comp_smul _ _ _ _ _ _ := mul_left_comm _ _ _

@[simp] theorem pt_comp_eq {a b : PtB k} {X Y Z : a ⟶ b} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    φ ≫ ψ = (φ * ψ : k) := rfl

@[simp] theorem pt_id_eq {a b : PtB k} (X : a ⟶ b) : 𝟙 X = (1 : k) := rfl

@[simp] theorem pt_whiskerLeft {a b c : PtB k} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ◁ η = η := rfl

@[simp] theorem pt_whiskerRight {a b c : PtB k} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    η ▷ h = η := rfl

@[simp] theorem pt_associator_hom {a b c d : PtB k} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom = (1 : k) := rfl

@[simp] theorem pt_associator_inv {a b c d : PtB k} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv = (1 : k) := rfl

@[simp] theorem pt_leftUnitor_hom {a b : PtB k} (f : a ⟶ b) : (λ_ f).hom = (1 : k) := rfl

@[simp] theorem pt_leftUnitor_inv {a b : PtB k} (f : a ⟶ b) : (λ_ f).inv = (1 : k) := rfl

@[simp] theorem pt_rightUnitor_hom {a b : PtB k} (f : a ⟶ b) : (ρ_ f).hom = (1 : k) := rfl

@[simp] theorem pt_rightUnitor_inv {a b : PtB k} (f : a ⟶ b) : (ρ_ f).inv = (1 : k) := rfl

def ptOneIso {a b : PtB k} (X Y : a ⟶ b) : X ≅ Y where
  hom := (1 : k)
  inv := (1 : k)
  hom_inv_id := mul_one (1 : k)
  inv_hom_id := mul_one (1 : k)

@[simp] theorem ptOneIso_hom {a b : PtB k} (X Y : a ⟶ b) : (ptOneIso k X Y).hom = (1 : k) := rfl

@[simp] theorem ptOneIso_inv {a b : PtB k} (X Y : a ⟶ b) : (ptOneIso k X Y).inv = (1 : k) := rfl

def ptMul : PtB k × PtB k ⥤ᵖ PtB k where
  obj _ := ⟨⟩
  map _ := (⟨⟩ : PtHom k)
  map₂ η := (η.1 * η.2 : k)
  mapId _ := ptOneIso k _ _
  mapComp _ _ := ptOneIso k _ _
  map₂_id := by intros; exact mul_one _
  map₂_comp := by intros; exact mul_mul_mul_comm _ _ _ _
  map₂_whisker_left := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_whisker_right := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_associator := by intros; simp
  map₂_left_unitor := by intros; simp
  map₂_right_unitor := by intros; simp

end

theorem pt_iso_heq {k : Type} [Field k] {a b : PtB k} {X X' Y Y' : a ⟶ b} (hX : X = X')
    (hY : Y = Y') (e : X ≅ Y) (e' : X' ≅ Y') (h : (e.hom : k) = e'.hom) : HEq e e' := by
  subst hX hY
  exact heq_of_eq (Iso.ext h)

theorem pt_pf_eq {k : Type} [Field k] {B : Type*} [Bicategory B] (F G : B ⥤ᵖ PtB k)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : k) = G.map₂ η)
    (hId : ∀ a, ((F.mapId a).hom : k) = (G.mapId a).hom)
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : k) = (G.mapComp f g).hom) : F = G := by
  have hP : F.toPrelaxFunctor = G.toPrelaxFunctor := by
    rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, _, _⟩
    rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, _, _⟩
    have h0 : Fo = Go := funext fun _ => rfl
    subst h0
    have h1' : @Fm = @Gm := by funext a b f; rfl
    subst h1'
    have h3 : @Fm₂ = @Gm₂ := by funext a b f g η; exact h₂ η
    subst h3
    rfl
  exact pseudofunctor_ext_of_heq hP
    (fun a => pt_iso_heq rfl rfl _ _ (hId a))
    (fun f g => pt_iso_heq rfl rfl _ _ (hComp f g))

section
variable (k : Type) [Field k]

abbrev pointGray : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := PtB k
  id _ := ⟨⟩
  comp _ _ _ := ptMul k
  comp_isCubical _ _ _ :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  id_comp _ _ := pt_pf_eq _ _ (fun _ => one_mul _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
  comp_id _ _ := pt_pf_eq _ _ (fun _ => mul_one _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
  assoc _ _ _ _ := pt_pf_eq _ _ (fun _ => mul_assoc _ _ _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_))
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_))

end

abbrev pointGrayQ : GrayCategory.{0, 0, 0, 0} := pointGray ℚ


structure PuncturedCube (n : ℕ) : Type

theorem puncturedCube_heq {m n : ℕ} (h : m = n) :
    HEq (⟨⟩ : PuncturedCube m) (⟨⟩ : PuncturedCube n) := by
  subst h; rfl

def holeDiagrams :
    CategoryTheory.GrayCategory.CubeDiagrams.{0, 0, 0, 0, 0} pointGrayQ where
  Diagram L _ := PuncturedCube L.length
  id _ := ⟨⟩
  insert _ _ _ := ⟨⟩
  perm _ _ := ⟨⟩
  id_insert _ := puncturedCube_heq (by simp)
  insert_id {L} {_} _ i := puncturedCube_heq (by
    have hi := i.2
    simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]
    omega)
  insert_assoc {L} {M} {N} {_} _ i _ j _ k _ _ _ := puncturedCube_heq (by
    have hi := i.2
    have hj := j.2
    have hk' := k.2
    simp only [List.length_append, List.length_take, List.length_drop] at hk' ⊢
    omega)
  insert_comm {L} {M} {N} {_} _ i j _ _ _ _ _ _ _ _ _ _ _ := puncturedCube_heq (by
    have hi := i.2
    have hj := j.2
    simp only [List.length_append, List.length_take, List.length_drop]
    omega)
  perm_one _ := puncturedCube_heq (by simp)
  perm_mul _ _ _ _ _ := puncturedCube_heq (by simp)
  insert_perm {L} {M} {_} _ i _ _ _ _ _ := puncturedCube_heq (by
    have hi := i.2
    simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn])
  perm_insert {L} {M} {_} _ _ i j _ _ _ _ _ _ _ := puncturedCube_heq (by
    have hi := i.2
    have hj := j.2
    simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn] at hi ⊢
    omega)

def holeEvaluation :
    CategoryTheory.GrayCategory.CubeEvaluation pointGrayQ ℚ holeDiagrams where
  eval {L} {_} _ := MultilinearMap.mkPiAlgebra ℚ (Fin L.length) ℚ
  eval_id X φ := by
    change (∏ i : Fin 1, (φ i : ℚ)) = φ 0
    simp
  eval_insert {L} {M} {_} Γ i Δ φ χ ψ hχ hψ hψ' hψi := by
    change (∏ a, (φ a : ℚ)) = ∏ a, (ψ a : ℚ)
    have hψi' : (ψ i : ℚ) = 1 * ∏ b, (χ b : ℚ) := by rw [one_mul]; exact hψi
    refine (one_mul _).symm.trans ?_
    exact prod_insert_reindex (n := L.length)
      (len := (L.take i ++ M ++ L.drop (i + 1)).length)
      i i.2 (by simp; omega) (fun a => (φ a : ℚ)) (fun b => (χ b : ℚ)) (fun a => (ψ a : ℚ))
      1
      (fun a b h => eq_of_heq (hχ a b h)) (fun a a' h h' => eq_of_heq (hψ a a' h h'))
      (fun a a' h h' => eq_of_heq (hψ' a a' h h')) hψi'
  eval_perm {L} {_} Γ σ φ ψ hψ := by
    change (∏ a, (φ a : ℚ)) = ∏ a, (ψ a : ℚ)
    have hlen : (List.ofFn (L.get ∘ σ)).length = L.length := List.length_ofFn
    refine (Fintype.prod_equiv (finCongr hlen) (fun a => (φ a : ℚ))
      (fun c => (ψ (σ c) : ℚ)) fun a => ?_).trans (Equiv.prod_comp σ fun c => (ψ c : ℚ))
    exact eq_of_heq (hψ a (σ (finCongr hlen a)) (finCongr hlen a) rfl rfl)

def pointCube : CategoryTheory.GrayCategory.Cube pointGrayQ where
  a := PUnit.unit
  b := PUnit.unit
  f := ⟨⟩
  g := ⟨⟩
  bottom := (⟨⟩ : PtHom ℚ)
  top := (⟨⟩ : PtHom ℚ)

theorem holeEvaluation_two_three :
    holeEvaluation.eval (L := [pointCube, pointCube]) (X := pointCube) ⟨⟩
      (fun i => (![2, 3] : Fin 2 → ℚ) i) = (6 : ℚ) := by
  change ∏ i : Fin 2, (![2, 3] : Fin 2 → ℚ) i = 6
  rw [Fin.prod_univ_two]
  norm_num

theorem holeEvaluation_nil :
    holeEvaluation.eval (L := []) (X := pointCube) ⟨⟩ (fun _ => (0 : ℚ)) = (1 : ℚ) := by
  change ∏ _ : Fin 0, (0 : ℚ) = 1
  rw [Finset.univ_eq_empty, Finset.prod_empty]

theorem holeEvaluation_ne :
    holeEvaluation.eval (L := [pointCube, pointCube]) (X := pointCube) ⟨⟩
        (fun i => (![2, 3] : Fin 2 → ℚ) i) ≠
      holeEvaluation.eval (L := [pointCube, pointCube]) (X := pointCube) ⟨⟩
        (fun _ => (1 : ℚ)) := by
  change ∏ i : Fin 2, (![2, 3] : Fin 2 → ℚ) i ≠ ∏ _ : Fin 2, (1 : ℚ)
  rw [Fin.prod_univ_two, Finset.prod_const_one]
  norm_num

end QT.Witnesses.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.GrayCategory
