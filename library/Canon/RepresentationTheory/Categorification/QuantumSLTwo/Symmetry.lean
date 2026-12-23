import Canon.CategoryTheory.Bicategory.TwoCategory.Basic
import Canon.RepresentationTheory.Categorification.QuantumSLTwo.Relations
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Preadditive.Transfer

universe w v u

open CategoryTheory Bicategory

namespace Bicategory.Opposite

open Limits GradedPreadditive

variable {B : Type u} [Bicategory.{w, v} B]

def unopFunctorFullyFaithful (a b : Bᵒᵖ) : (unopFunctor a b).FullyFaithful where
  preimage η := Hom2.op2' η

variable [∀ a b : B, Preadditive (a ⟶ b)]

instance homPreadditive (a b : Bᵒᵖ) : Preadditive (a ⟶ b) :=
  Preadditive.ofFullyFaithful (unopFunctorFullyFaithful a b)

instance isLocallyAdditive [IsLocallyAdditive B] : IsLocallyAdditive Bᵒᵖ where
  homBiproducts a b :=
    haveI : (unopFunctor a b).IsEquivalence :=
      { faithful := (unopFunctorFullyFaithful a b).faithful
        full := (unopFunctorFullyFaithful a b).full
        essSurj := ⟨fun Y => ⟨Y.op, ⟨Iso.refl _⟩⟩⟩ }
    haveI : HasFiniteProducts (a ⟶ b) :=
      ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (unopFunctor a b)⟩
    HasFiniteBiproducts.of_hasFiniteProducts
  whiskerLeft_add f _ _ _ _ := congrArg Hom2.op2' (IsLocallyAdditive.add_whiskerRight _ _ f.unop)
  add_whiskerRight _ _ h := congrArg Hom2.op2' (IsLocallyAdditive.whiskerLeft_add h.unop _ _)

variable [∀ a b : B, GradedAdditive (a ⟶ b)]

def unop2AddEquiv {a b : Bᵒᵖ} (f g : a ⟶ b) : (f ⟶ g) ≃+ (f.unop ⟶ g.unop) where
  toFun := Hom2.unop2
  invFun := Hom2.op2'
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance homGradedAdditive (a b : Bᵒᵖ) : GradedAdditive (a ⟶ b) where
  homDeg f g s := (homDeg f.unop g.unop s).comap (unop2AddEquiv f g).toAddMonoidHom
  isInternal f g := by
    let H := homDeg f.unop g.unop
    let K := fun s => (H s).comap (unop2AddEquiv f g).toAddMonoidHom
    let φ : ∀ s, K s ≃+ H s := fun s =>
      { toFun := fun x => ⟨x.1.unop2, x.2⟩
        invFun := fun y => ⟨Hom2.op2' y.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have key : ∀ z : DirectSum ℤ fun s => K s,
        DirectSum.coeAddMonoidHom K z = (unop2AddEquiv f g).symm
          (DirectSum.coeAddMonoidHom H (DFinsupp.mapRange.addEquiv φ z)) := by
      intro z
      induction z using DirectSum.induction_on with
      | zero => rfl
      | of s x =>
        simp only [DirectSum.of, DFinsupp.mapRange.addEquiv_apply]
        rfl

      | add x y hx hy => simp only [map_add, hx, hy]
    have hcoe : ⇑(DirectSum.coeAddMonoidHom K) = (unop2AddEquiv f g).symm ∘
        DirectSum.coeAddMonoidHom H ∘ DFinsupp.mapRange.addEquiv φ := funext key
    show Function.Bijective (DirectSum.coeAddMonoidHom K)
    rw [hcoe]
    exact (unop2AddEquiv f g).symm.bijective.comp
      ((isInternal f.unop g.unop).comp (DFinsupp.mapRange.addEquiv φ).bijective)
  id_mem f := id_mem f.unop
  comp_mem hη hθ := comp_mem hη hθ
  hasZeroObject := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := Opposite.unop b ⟶ Opposite.unop a)
    exact ⟨⟨Z.op, (IsZero.iff_id_eq_zero _).2
      (congrArg Hom2.op2' ((IsZero.iff_id_eq_zero _).1 hZ))⟩⟩
  exists_bicone X Y := by
    obtain ⟨c, ⟨hc⟩, h₁, h₂, h₃, h₄⟩ := GradedAdditive.exists_bicone X.unop Y.unop
    let c' : BinaryBicone X Y :=
      { pt := c.pt.op
        fst := Hom2.op2' c.fst
        snd := Hom2.op2' c.snd
        inl := Hom2.op2' c.inl
        inr := Hom2.op2' c.inr
        inl_fst := congrArg Hom2.op2' c.inl_fst
        inl_snd := congrArg Hom2.op2' c.inl_snd
        inr_fst := congrArg Hom2.op2' c.inr_fst
        inr_snd := congrArg Hom2.op2' c.inr_snd }
    exact ⟨c', ⟨isBinaryBilimitOfTotal c' (congrArg Hom2.op2' (IsBilimit.binary_total hc))⟩,
      h₁, h₂, h₃, h₄⟩

instance isGradedAdditive [IsGradedAdditive B] : IsGradedAdditive Bᵒᵖ where
  whiskerLeft_mem f := fun hη => IsGradedAdditive.whiskerRight_mem f.unop hη
  whiskerRight_mem h := fun hη => IsGradedAdditive.whiskerLeft_mem h.unop hη
  associator_mem {a _ _ d} f g h := by
    have inv_mem : ∀ {X Y : Opposite.unop d ⟶ Opposite.unop a} (e : X ≅ Y),
        e.hom ∈ homDeg X Y 0 → e.inv ∈ homDeg Y X 0 := by
      intro X Y e he
      classical
      let _ := (isInternal Y X).chooseDecomposition
      let _ := (isInternal Y Y).chooseDecomposition
      have hcomm : ∀ (u : Y ⟶ X) (n : ℤ),
          (DirectSum.decompose (homDeg Y Y) (u ≫ e.hom) n : Y ⟶ Y) =
            (DirectSum.decompose (homDeg Y X) u n : Y ⟶ X) ≫ e.hom := by
        intro u n
        refine DirectSum.Decomposition.inductionOn (homDeg Y X) ?_ ?_ ?_ u
        · simp only [zero_comp, DirectSum.decompose_zero, DirectSum.zero_apply,
            ZeroMemClass.coe_zero]
        · intro k u
          have hu : (u : Y ⟶ X) ≫ e.hom ∈ homDeg Y Y k := by
            simpa only [add_zero] using comp_mem u.2 he
          by_cases h : k = n
          · subst h
            rw [DirectSum.decompose_of_mem_same _ hu, DirectSum.decompose_of_mem_same _ u.2]
          · rw [DirectSum.decompose_of_mem_ne _ hu h, DirectSum.decompose_of_mem_ne _ u.2 h,
              zero_comp]
        · intro u v hu hv
          simp only [Preadditive.add_comp, DirectSum.decompose_add, DirectSum.add_apply,
            AddSubgroup.coe_add, hu, hv]
      have hzero : ∀ n ≠ 0, (DirectSum.decompose (homDeg Y X) e.inv n : Y ⟶ X) = 0 := by
        intro n hn
        have h1 : (DirectSum.decompose (homDeg Y X) e.inv n : Y ⟶ X) ≫ e.hom = 0 := by
          rw [← hcomm, e.inv_hom_id]
          exact DirectSum.decompose_of_mem_ne _ (id_mem Y) (Ne.symm hn)
        simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, zero_comp] using
          congrArg (· ≫ e.inv) h1
      rw [← DirectSum.sum_support_decompose (homDeg Y X) e.inv]
      refine sum_mem (fun n _ => ?_)
      by_cases hn : n = 0
      · subst hn
        exact (DirectSum.decompose (homDeg Y X) e.inv 0).2
      · rw [hzero n hn]
        exact zero_mem _
    exact inv_mem _ (IsGradedAdditive.associator_mem h.unop g.unop f.unop)
  leftUnitor_mem f := IsGradedAdditive.rightUnitor_mem f.unop
  rightUnitor_mem f := IsGradedAdditive.leftUnitor_mem f.unop

end Bicategory.Opposite

namespace CategoryTheory.Bicategory.Co

open Limits GradedPreadditive

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

instance homPreadditive (a b : Co B) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (a.unco ⟶ b.unco)ᵒᵖ)

instance isLocallyAdditive [IsLocallyAdditive B] : IsLocallyAdditive (Co B) where
  homBiproducts a b := HasFiniteBiproducts.of_hasFiniteProducts (C := (a.unco ⟶ b.unco)ᵒᵖ)
  whiskerLeft_add f _ _ η θ := Quiver.Hom.unop_inj
    (IsLocallyAdditive.whiskerLeft_add (Opposite.unop f) η.unop θ.unop)
  add_whiskerRight η θ h := Quiver.Hom.unop_inj
    (IsLocallyAdditive.add_whiskerRight η.unop θ.unop (Opposite.unop h))

def unopAddEquiv {a b : Co B} (f g : a ⟶ b) :
    (f ⟶ g) ≃+ (Opposite.unop g ⟶ Opposite.unop f) where
  toFun := Quiver.Hom.unop
  invFun := Quiver.Hom.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable [∀ a b : B, GradedAdditive (a ⟶ b)]

instance homGradedAdditive (a b : Co B) : GradedAdditive (a ⟶ b) where
  homDeg f g s :=
    (homDeg (Opposite.unop g) (Opposite.unop f) s).comap (unopAddEquiv f g).toAddMonoidHom
  isInternal f g := by
    let H := homDeg (Opposite.unop g) (Opposite.unop f)
    let K := fun s => (H s).comap (unopAddEquiv f g).toAddMonoidHom
    let φ : ∀ s, K s ≃+ H s := fun s =>
      { toFun := fun x => ⟨x.1.unop, x.2⟩
        invFun := fun y => ⟨y.1.op, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have key : ∀ z : DirectSum ℤ fun s => K s,
        DirectSum.coeAddMonoidHom K z = (unopAddEquiv f g).symm
          (DirectSum.coeAddMonoidHom H (DFinsupp.mapRange.addEquiv φ z)) := by
      intro z
      induction z using DirectSum.induction_on with
      | zero => rfl
      | of s x =>
        simp only [DirectSum.of, DFinsupp.mapRange.addEquiv_apply]
        rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    have hcoe : ⇑(DirectSum.coeAddMonoidHom K) = (unopAddEquiv f g).symm ∘
        DirectSum.coeAddMonoidHom H ∘ DFinsupp.mapRange.addEquiv φ := funext key
    show Function.Bijective (DirectSum.coeAddMonoidHom K)
    rw [hcoe]
    exact (unopAddEquiv f g).symm.bijective.comp
      ((isInternal (Opposite.unop g) (Opposite.unop f)).comp
        (DFinsupp.mapRange.addEquiv φ).bijective)
  id_mem f := id_mem (Opposite.unop f)
  comp_mem {_ _ _ s t η θ} hη hθ := by
    have h := comp_mem (f := θ.unop) (g := η.unop) hθ hη
    rw [add_comm t s] at h
    exact h
  hasZeroObject := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := a.unco ⟶ b.unco)
    exact ⟨⟨Opposite.op Z, (IsZero.iff_id_eq_zero _).2
      (congrArg Quiver.Hom.op ((IsZero.iff_id_eq_zero _).1 hZ))⟩⟩
  exists_bicone X Y := by
    obtain ⟨c, ⟨hc⟩, h₁, h₂, h₃, h₄⟩ :=
      GradedAdditive.exists_bicone (Opposite.unop X) (Opposite.unop Y)
    let c' : BinaryBicone X Y :=
      { pt := Opposite.op c.pt
        fst := c.inl.op
        snd := c.inr.op
        inl := c.fst.op
        inr := c.snd.op
        inl_fst := congrArg Quiver.Hom.op c.inl_fst
        inl_snd := congrArg Quiver.Hom.op c.inr_fst
        inr_fst := congrArg Quiver.Hom.op c.inl_snd
        inr_snd := congrArg Quiver.Hom.op c.inr_snd }
    exact ⟨c', ⟨isBinaryBilimitOfTotal c'
      (congrArg Quiver.Hom.op (IsBilimit.binary_total hc))⟩, h₃, h₄, h₁, h₂⟩

instance isGradedAdditive [IsGradedAdditive B] : IsGradedAdditive (Co B) := by
  have inv_mem : ∀ {a b : B} {X Y : a ⟶ b} (e : X ≅ Y),
      e.hom ∈ homDeg X Y 0 → e.inv ∈ homDeg Y X 0 := by
    intro a b X Y e he
    classical
    let _ := (isInternal Y X).chooseDecomposition
    let _ := (isInternal Y Y).chooseDecomposition
    have hcomm : ∀ (u : Y ⟶ X) (n : ℤ),
        (DirectSum.decompose (homDeg Y Y) (u ≫ e.hom) n : Y ⟶ Y) =
          (DirectSum.decompose (homDeg Y X) u n : Y ⟶ X) ≫ e.hom := by
      intro u n
      refine DirectSum.Decomposition.inductionOn (homDeg Y X) ?_ ?_ ?_ u
      · simp only [zero_comp, DirectSum.decompose_zero, DirectSum.zero_apply,
          ZeroMemClass.coe_zero]
      · intro k u
        have hu : (u : Y ⟶ X) ≫ e.hom ∈ homDeg Y Y k := by
          simpa only [add_zero] using comp_mem u.2 he
        by_cases h : k = n
        · subst h
          rw [DirectSum.decompose_of_mem_same _ hu, DirectSum.decompose_of_mem_same _ u.2]
        · rw [DirectSum.decompose_of_mem_ne _ hu h, DirectSum.decompose_of_mem_ne _ u.2 h,
            zero_comp]
      · intro u v hu hv
        simp only [Preadditive.add_comp, DirectSum.decompose_add, DirectSum.add_apply,
          AddSubgroup.coe_add, hu, hv]
    have hzero : ∀ n ≠ 0, (DirectSum.decompose (homDeg Y X) e.inv n : Y ⟶ X) = 0 := by
      intro n hn
      have h1 : (DirectSum.decompose (homDeg Y X) e.inv n : Y ⟶ X) ≫ e.hom = 0 := by
        rw [← hcomm, e.inv_hom_id]
        exact DirectSum.decompose_of_mem_ne _ (id_mem Y) (Ne.symm hn)
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, zero_comp] using
        congrArg (· ≫ e.inv) h1
    rw [← DirectSum.sum_support_decompose (homDeg Y X) e.inv]
    refine sum_mem (fun n _ => ?_)
    by_cases hn : n = 0
    · subst hn
      exact (DirectSum.decompose (homDeg Y X) e.inv 0).2
    · rw [hzero n hn]
      exact zero_mem _
  exact
    { whiskerLeft_mem := fun f _ _ η _ hη =>
        IsGradedAdditive.whiskerLeft_mem (η := η.unop) (Opposite.unop f) hη
      whiskerRight_mem := fun {_ _ _ _ _ η} h _ hη =>
        IsGradedAdditive.whiskerRight_mem (η := η.unop) (Opposite.unop h) hη
      associator_mem := fun f g h => inv_mem _
        (IsGradedAdditive.associator_mem (Opposite.unop f) (Opposite.unop g) (Opposite.unop h))
      leftUnitor_mem := fun f => inv_mem _ (IsGradedAdditive.leftUnitor_mem (Opposite.unop f))
      rightUnitor_mem := fun f => inv_mem _ (IsGradedAdditive.rightUnitor_mem (Opposite.unop f)) }

end CategoryTheory.Bicategory.Co

namespace KhovanovLauda

def Gen.omegaTilde : {a b : Weight} → Gen a b → Gen (@Neg.neg ℤ _ a) (@Neg.neg ℤ _ b)
  | _, _, .E n => Quiver.homOfEq (V := Weight) (X' := (-n : ℤ)) (Y' := (-(n + 2) : ℤ))
      (Gen.F (-(n + 2))) (show (-(n + 2) + 2 : ℤ) = -n by omega) rfl
  | _, _, .F n => Quiver.homOfEq (V := Weight) (X' := (-(n + 2) : ℤ)) (Y' := (-n : ℤ))
      (Gen.E (-(n + 2))) rfl (show (-(n + 2) + 2 : ℤ) = -n by omega)

def omegaPrefunctor : Weight ⥤q Weight where
  obj a := @Neg.neg ℤ _ a
  map := Gen.omegaTilde

def Gen.sigmaTilde : {a b : Weight} → Gen a b → Gen (@Neg.neg ℤ _ b) (@Neg.neg ℤ _ a)
  | _, _, .E n => Quiver.homOfEq (V := Weight) (X' := (-(n + 2) : ℤ)) (Y' := (-n : ℤ))
      (Gen.E (-(n + 2))) rfl (show (-(n + 2) + 2 : ℤ) = -n by omega)
  | _, _, .F n => Quiver.homOfEq (V := Weight) (X' := (-n : ℤ)) (Y' := (-(n + 2) : ℤ))
      (Gen.F (-(n + 2))) (show (-(n + 2) + 2 : ℤ) = -n by omega) rfl

def reverseWord (φ : Weight → Weight) (f : ∀ {a b : Weight}, Gen a b → Gen (φ b) (φ a))
    {a : Weight} : {b : Weight} → Quiver.Path a b → Quiver.Path (φ b) (φ a)
  | _, .nil => .nil
  | _, .cons p g => Quiver.Path.comp (.cons .nil (f g)) (reverseWord φ f p)

def Gen.tauTilde : {a b : Weight} → Gen a b → Gen b a
  | _, _, .E n => .F n
  | _, _, .F n => .E n

def Gen.adjointShift : {a b : Weight} → Gen a b → ℤ
  | _, _, .E n => -(n + 1)
  | _, _, .F n => n + 1

def wordAdjointShift {a : Weight} : {b : Weight} → Quiver.Path a b → ℤ
  | _, .nil => 0
  | _, .cons p g => wordAdjointShift p + Gen.adjointShift g

namespace OneMorphism

def psiTilde {a b : Weight} (x : OneMorphism a b) : OneMorphism a b :=
  List.map (fun t => (t.1, -t.2)) x

def omegaTilde {a b : Weight} (x : OneMorphism a b) :
    OneMorphism (@Neg.neg ℤ _ a) (@Neg.neg ℤ _ b) :=
  List.map (fun t => (omegaPrefunctor.mapPath t.1, t.2)) x

def sigmaTilde {a b : Weight} (x : OneMorphism a b) :
    OneMorphism (@Neg.neg ℤ _ b) (@Neg.neg ℤ _ a) :=
  List.map (fun t => (reverseWord (fun c => (@Neg.neg ℤ _ c)) Gen.sigmaTilde t.1, t.2)) x

def tauTilde {a b : Weight} (x : OneMorphism a b) : OneMorphism b a :=
  List.map (fun t => (reverseWord (fun c => c) Gen.tauTilde t.1, -t.2 + wordAdjointShift t.1)) x

def tauTildeInv {a b : Weight} (x : OneMorphism a b) : OneMorphism b a :=
  List.map (fun t => (reverseWord (fun c => c) Gen.tauTilde t.1, -t.2 - wordAdjointShift t.1)) x

end OneMorphism

inductive TwoGen : {a b : Weight} → Quiver.Path a b → Quiver.Path a b → Type
  | dot {a b : Weight} (g : Gen a b) : TwoGen (.cons .nil g) (.cons .nil g)
  | cross {a b c : Weight} (g : Gen a b) (g' : Gen b c) (h : @Ne ℤ a c) :
      TwoGen (.cons (.cons .nil g) g') (.cons (.cons .nil g) g')
  | cup {a b : Weight} (g : Gen a b) (g' : Gen b a) : TwoGen .nil (.cons (.cons .nil g) g')
  | cap {a b : Weight} (g : Gen a b) (g' : Gen b a) : TwoGen (.cons (.cons .nil g) g') .nil

namespace TwoGen

def psiTilde {a b : Weight} {x y : Quiver.Path a b} : TwoGen x y → TwoGen y x
  | .dot g => .dot g
  | .cross g g' h => .cross g g' h
  | .cup g g' => .cap g g'
  | .cap g g' => .cup g g'

def omegaTilde {a b : Weight} {x y : Quiver.Path a b} :
    TwoGen x y → ℤ × TwoGen (omegaPrefunctor.mapPath x) (omegaPrefunctor.mapPath y)
  | .dot g => (1, .dot (Gen.omegaTilde g))
  | .cross g g' h => (-1, .cross (Gen.omegaTilde g) (Gen.omegaTilde g') fun e => h (neg_inj.mp e))
  | .cup g g' => (1, .cup (Gen.omegaTilde g) (Gen.omegaTilde g'))
  | .cap g g' => (1, .cap (Gen.omegaTilde g) (Gen.omegaTilde g'))

def sigmaTilde {a b : Weight} {x y : Quiver.Path a b} :
    TwoGen x y → ℤ × TwoGen (reverseWord (fun c => (@Neg.neg ℤ _ c)) Gen.sigmaTilde x)
      (reverseWord (fun c => (@Neg.neg ℤ _ c)) Gen.sigmaTilde y)
  | .dot g => (1, .dot (Gen.sigmaTilde g))
  | .cross g g' h =>
      (-1, .cross (Gen.sigmaTilde g') (Gen.sigmaTilde g) fun e => h (neg_inj.mp e).symm)
  | .cup g g' => (1, .cup (Gen.sigmaTilde g') (Gen.sigmaTilde g))
  | .cap g g' => (1, .cap (Gen.sigmaTilde g') (Gen.sigmaTilde g))

def degree : {a b : Weight} → {x y : Quiver.Path a b} → TwoGen x y → ℤ
  | _, _, _, _, .dot _ => 2
  | _, _, _, _, .cross _ _ _ => -2
  | a, _, _, _, .cup g _ => 1 + @HMul.hMul ℤ ℤ ℤ _ g.sign a
  | a, _, _, _, .cap g _ => 1 + @HMul.hMul ℤ ℤ ℤ _ g.sign a

end TwoGen

namespace Generators

variable {B : Type u} [Bicategory.{w, v} B] (G : Generators B)

def adjointWord {a : Weight} : {b : Weight} → Quiver.Path a b → (G.obj b ⟶ G.obj a)
  | _, .nil => 𝟙 _
  | _, .cons p g => G.gen (Gen.tauTilde g) ≫ adjointWord p

def genDot : {a b : Weight} → (g : Gen a b) → (G.gen g ⟶ G.gen g)
  | _, _, .E n => G.dot n
  | _, _, .F n => G.dotF n

def genCross : {a b c : Weight} → (g : Gen a b) → (g' : Gen b c) → @Ne ℤ a c →
    (G.gen g ≫ G.gen g' ⟶ G.gen g ≫ G.gen g')
  | _, _, _, .E n, g', h => by
    have hc : ∀ {x y : Weight} (k : Gen x y), @Eq ℤ x (n + 2) → @Ne ℤ n y →
        @Eq ℤ y (n + 2 + 2) := by
      intro x y k
      cases k
      · intro h1 _; subst h1; rfl
      · intro h1 h2; exact absurd (by omega) h2
    obtain rfl := hc g' rfl h
    have hg : ∀ {x y : Weight} (k : Gen x y), @Eq ℤ x (n + 2) → @Eq ℤ y (n + 2 + 2) →
        HEq k (Gen.E (n + 2)) := by
      intro x y k
      cases k
      · intro h1 _; subst h1; exact HEq.rfl
      · intro h1 h2; exact (by omega : False).elim
    obtain rfl := eq_of_heq (hg g' rfl rfl)
    exact G.cross n
  | _, _, _, .F _, .E _, h => absurd rfl h
  | _, _, _, .F _, .F k, _ => G.crossF k

def genCup : {a b : Weight} → (g : Gen a b) → (g' : Gen b a) →
    (𝟙 (G.obj a) ⟶ G.gen g ≫ G.gen g')
  | _, _, .E n, g' => by
    have key : ∀ {x y : Weight} (k : Gen x y), @Eq ℤ x (n + 2) → @Eq ℤ y n →
        HEq k (Gen.F n) := by
      intro x y k
      cases k
      · intro h1 h2; exact (by omega : False).elim
      · intro _ h2; subst h2; exact HEq.rfl
    obtain rfl := eq_of_heq (key g' rfl rfl)
    exact G.cupEF n
  | _, _, .F n, g' => by
    have key : ∀ {x y : Weight} (k : Gen x y), @Eq ℤ x n → @Eq ℤ y (n + 2) →
        HEq k (Gen.E n) := by
      intro x y k
      cases k
      · intro h1 _; subst h1; exact HEq.rfl
      · intro h1 h2; exact (by omega : False).elim
    obtain rfl := eq_of_heq (key g' rfl rfl)
    exact G.cupFE n

def genCap : {a b : Weight} → (g : Gen a b) → (g' : Gen b a) →
    (G.gen g ≫ G.gen g' ⟶ 𝟙 (G.obj a))
  | _, _, .E n, g' => by
    have key : ∀ {x y : Weight} (k : Gen x y), @Eq ℤ x (n + 2) → @Eq ℤ y n →
        HEq k (Gen.F n) := by
      intro x y k
      cases k
      · intro h1 h2; exact (by omega : False).elim
      · intro _ h2; subst h2; exact HEq.rfl
    obtain rfl := eq_of_heq (key g' rfl rfl)
    exact G.capEF n
  | _, _, .F n, g' => by
    have key : ∀ {x y : Weight} (k : Gen x y), @Eq ℤ x n → @Eq ℤ y (n + 2) →
        HEq k (Gen.E n) := by
      intro x y k
      cases k
      · intro h1 _; subst h1; exact HEq.rfl
      · intro h1 h2; exact (by omega : False).elim
    obtain rfl := eq_of_heq (key g' rfl rfl)
    exact G.capFE n

def twoGen : {a b : Weight} → {x y : Quiver.Path a b} → TwoGen x y → (G.word x ⟶ G.word y)
  | _, _, _, _, .dot g => 𝟙 _ ◁ G.genDot g
  | _, _, _, _, .cross g g' h =>
      (λ_ _).hom ▷ G.gen g' ≫ G.genCross g g' h ≫ (λ_ _).inv ▷ G.gen g'
  | _, _, _, _, .cup g g' => G.genCup g g' ≫ (λ_ _).inv ▷ G.gen g'
  | _, _, _, _, .cap g g' => (λ_ _).hom ▷ G.gen g' ≫ G.genCap g g'

def psiTilde : Generators (Co B) where
  obj n := ⟨G.obj n⟩
  E n := .op (G.E n)
  F n := .op (G.F n)
  dot n := (G.dot n).op
  dotF n := (G.dotF n).op
  cross n := (G.cross n).op
  crossF n := (G.crossF n).op
  cupEF n := (G.capEF n).op
  capFE n := (G.cupFE n).op
  cupFE n := (G.capFE n).op
  capEF n := (G.cupEF n).op

def wordComp {a b : Weight} (p : Quiver.Path a b) :
    {c : Weight} → (q : Quiver.Path b c) → (G.word (p.comp q) ≅ G.word p ≫ G.word q)
  | _, .nil => (ρ_ _).symm
  | _, .cons q g => whiskerRightIso (wordComp p q) (G.gen g) ≪≫ α_ _ _ _

def adjointWordIso {a : Weight} :
    {b : Weight} → (p : Quiver.Path a b) →
      (G.adjointWord p ≅ G.word (reverseWord (fun c => c) Gen.tauTilde p))
  | _, .nil => Iso.refl _
  | _, .cons p g => whiskerLeftIso (G.gen (Gen.tauTilde g)) (adjointWordIso p) ≪≫
      whiskerRightIso (λ_ _).symm _ ≪≫
        (G.wordComp (.cons .nil (Gen.tauTilde g)) (reverseWord (fun c => c) Gen.tauTilde p)).symm

variable {G}

noncomputable def genAdjRight (h : G.Biadjoint) :
    {a b : Weight} → (g : Gen a b) → G.gen g ⊣ G.gen (Gen.tauTilde g)
  | _, _, .E n => adjEF h n
  | _, _, .F n => adjFE h n

noncomputable def genAdjLeft (h : G.Biadjoint) :
    {a b : Weight} → (g : Gen a b) → G.gen (Gen.tauTilde g) ⊣ G.gen g
  | _, _, .E n => adjFE h n
  | _, _, .F n => adjEF h n

noncomputable def wordAdjRight (h : G.Biadjoint) {a : Weight} :
    {b : Weight} → (p : Quiver.Path a b) → G.word p ⊣ G.adjointWord p
  | _, .nil => Adjunction.id _
  | _, .cons p g => (wordAdjRight h p).comp (genAdjRight h g)

noncomputable def wordAdjLeft (h : G.Biadjoint) {a : Weight} :
    {b : Weight} → (p : Quiver.Path a b) → G.adjointWord p ⊣ G.word p
  | _, .nil => Adjunction.id _
  | _, .cons p g => (genAdjLeft h g).comp (wordAdjLeft h p)

noncomputable def tauTildeMate (h : G.Biadjoint) {a b : Weight} {p q : Quiver.Path a b}
    (ζ : G.word p ⟶ G.word q) : G.adjointWord q ⟶ G.adjointWord p :=
  conjugateEquiv (wordAdjRight h q) (wordAdjRight h p) ζ

noncomputable def tauTildeInvMate (h : G.Biadjoint) {a b : Weight} {p q : Quiver.Path a b}
    (ζ : G.word p ⟶ G.word q) : G.adjointWord q ⟶ G.adjointWord p :=
  (conjugateEquiv (wordAdjLeft h p) (wordAdjLeft h q)).symm ζ

variable (G)

def fAt {a b : ℤ} (h : a = b + 2) : G.obj a ⟶ G.obj b := eqToHom (congrArg G.obj h) ≫ G.F b

def eAt {a b : ℤ} (h : a = b + 2) : G.obj b ⟶ G.obj a := G.E b ≫ eqToHom (congrArg G.obj h.symm)

def crossFAt {a b c : ℤ} (h : a = b + 2) (h' : b = c + 2) :
    G.fAt h ≫ G.fAt h' ⟶ G.fAt h ≫ G.fAt h' := by
  subst h' h
  exact (λ_ _).hom ▷ _ ≫ _ ◁ (λ_ _).hom ≫ G.crossF c ≫ _ ◁ (λ_ _).inv ≫ (λ_ _).inv ▷ _

def crossEAt {a b c : ℤ} (h : a = b + 2) (h' : c = a + 2) :
    G.eAt h ≫ G.eAt h' ⟶ G.eAt h ≫ G.eAt h' := by
  subst h' h
  exact (ρ_ _).hom ▷ _ ≫ _ ◁ (ρ_ _).hom ≫ G.cross b ≫ _ ◁ (ρ_ _).inv ≫ (ρ_ _).inv ▷ _

def cupFEAt {a b : ℤ} (h : a = b + 2) : 𝟙 (G.obj a) ⟶ G.fAt h ≫ G.eAt h := by
  subst h
  exact G.cupFE b ≫ (λ_ _).inv ▷ _ ≫ _ ◁ (ρ_ _).inv

def capFEAt {a b : ℤ} (h : a = b + 2) : G.fAt h ≫ G.eAt h ⟶ 𝟙 (G.obj a) := by
  subst h
  exact _ ◁ (ρ_ _).hom ≫ (λ_ _).hom ▷ _ ≫ G.capFE b

def cupEFAt {a b : ℤ} (h : a = b + 2) : 𝟙 (G.obj b) ⟶ G.eAt h ≫ G.fAt h := by
  subst h
  exact G.cupEF b ≫ (ρ_ _).inv ▷ _ ≫ _ ◁ (λ_ _).inv

def capEFAt {a b : ℤ} (h : a = b + 2) : G.eAt h ≫ G.fAt h ⟶ 𝟙 (G.obj b) := by
  subst h
  exact _ ◁ (λ_ _).hom ≫ (ρ_ _).hom ▷ _ ≫ G.capEF b

variable [∀ a b : B, Preadditive (a ⟶ b)]

def omegaTilde : Generators B where
  obj n := G.obj (-n)
  E n := G.fAt (by omega : -n = -(n + 2) + 2)
  F n := G.eAt (by omega : -n = -(n + 2) + 2)
  dot _ := eqToHom _ ◁ G.dotF _
  dotF _ := G.dot _ ▷ eqToHom _
  cross _ := -G.crossFAt _ _
  crossF _ := -G.crossEAt _ _
  cupEF _ := G.cupFEAt _
  capFE _ := G.capEFAt _
  cupFE _ := G.cupEFAt _
  capEF _ := G.capFEAt _

def sigmaTilde : Generators Bᵒᵖ where
  obj n := Opposite.op (G.obj (-n))
  E n := (G.eAt (by omega : -n = -(n + 2) + 2)).op
  F n := (G.fAt (by omega : -n = -(n + 2) + 2)).op
  dot n := Bicategory.Opposite.op2
    (G.dot (-(n + 2)) ▷ eqToHom (congrArg G.obj (by omega : -(n + 2) + 2 = -n)))
  dotF n := Bicategory.Opposite.op2
    (eqToHom (congrArg G.obj (by omega : -n = -(n + 2) + 2)) ◁ G.dotF (-(n + 2)))
  cross n := Bicategory.Opposite.op2
    (-G.crossEAt (by omega : -(n + 2) = -(n + 2 + 2) + 2) (by omega : -n = -(n + 2) + 2))
  crossF n := Bicategory.Opposite.op2
    (-G.crossFAt (by omega : -n = -(n + 2) + 2) (by omega : -(n + 2) = -(n + 2 + 2) + 2))
  cupEF n := Bicategory.Opposite.op2 (G.cupFEAt (by omega : -n = -(n + 2) + 2))
  capFE n := Bicategory.Opposite.op2 (G.capEFAt (by omega : -n = -(n + 2) + 2))
  cupFE n := Bicategory.Opposite.op2 (G.cupEFAt (by omega : -n = -(n + 2) + 2))
  capEF n := Bicategory.Opposite.op2 (G.capFEAt (by omega : -n = -(n + 2) + 2))

end Generators

end KhovanovLauda
