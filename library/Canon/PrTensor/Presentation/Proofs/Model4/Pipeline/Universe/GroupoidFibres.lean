import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Isofibration
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Simplicial sets inside nerves of groupoids

A map from a Kan complex to a product of two simplicial sets inside nerves of groupoids is a Kan
fibration as soon as edges lift, and edges lift when isomorphisms do. A simplicial set inside the
nerve of a groupoid all of whose edges are identities up to equalities of their ends is discrete.

Original citation: Goerss, Jardine, Simplicial homotopy theory.
See more: Stacks Project, chapter simplicial; Lurie, Higher Topos Theory, arXiv:math/0608040,
Example 2.0.0.1; Lurie, Kerodon.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra Limits
open CartesianMonoidalCategory (lift fst snd)
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Universe

open Canon

section Transport

variable {A B : Type w} [Category.{w} A] [Category.{w} B]

/-- A morphism is an identity up to an equality of its ends. -/
def IsEqToHom {x y : A} (u : x ⟶ y) : Prop :=
  ∃ h : x = y, u = eqToHom h

theorem IsEqToHom.inv {x y : A} {e : x ≅ y} (h : IsEqToHom e.hom) : IsEqToHom e.inv := by
  obtain ⟨rfl, he⟩ := h
  exact ⟨rfl, by simpa [he] using e.hom_inv_id⟩

theorem IsEqToHom.comp {x y z : A} {u : x ⟶ y} {v : y ⟶ z} (hu : IsEqToHom u) (hv : IsEqToHom v) :
    IsEqToHom (u ≫ v) := by
  obtain ⟨rfl, rfl⟩ := hu
  obtain ⟨rfl, rfl⟩ := hv
  exact ⟨rfl, Category.comp_id _⟩

theorem isEqToHom_eqToHom {x y : A} (h : x = y) : IsEqToHom (eqToHom h) :=
  ⟨h, rfl⟩

theorem eqToHom_loop {x y z : A} (p : x = y) (q : y = z) (r : z = x) :
    eqToHom p ≫ eqToHom q ≫ eqToHom r = 𝟙 x := by
  subst p q
  simp

theorem isEqToHom_of_heq_id {x y : A} {u : x ⟶ y} (h : y = x) (e : HEq u (𝟙 x)) :
    IsEqToHom u := by
  subst h
  exact ⟨rfl, eq_of_heq e⟩

/-- A functor equal to the identity reflects identities up to equalities. -/
theorem IsEqToHom.of_map_of_eq_id {F : A ⥤ A} (hF : F = 𝟭 A) {x y : A} {u : x ⟶ y}
    (h : IsEqToHom (F.map u)) : IsEqToHom u := by
  subst hF
  exact h

theorem IsEqToHom.map (F : A ⥤ B) {x y : A} {u : x ⟶ y} (h : IsEqToHom u) :
    IsEqToHom (F.map u) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, F.map_id x⟩

theorem IsEqToHom.heq_id {x y : A} {u : x ⟶ y} (h : IsEqToHom u) : HEq u (𝟙 x) := by
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- A natural transformation with components identities up to equalities is one. -/
theorem IsEqToHom.of_app {I : Type} [Category.{0} I] {F G : I ⥤ B} {α : F ⟶ G} (h : ∀ a, IsEqToHom
    (α.app a)) :
    IsEqToHom α := by
  choose ho hα using h
  refine ⟨CategoryTheory.Functor.ext ho fun a b f ↦ ?_, NatTrans.ext (funext fun a ↦ ?_)⟩
  · have := α.naturality f
    rw [hα, hα] at this
    rw [← Category.assoc, ← this]
    simp
  · rw [hα, eqToHom_app]

theorem IsEqToHom.app {I : Type} [Category.{0} I] {F G : I ⥤ B} {α : F ⟶ G} (h : IsEqToHom α)
    (a : I) :
    IsEqToHom (α.app a) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- In the core, a morphism is an identity up to equality when its underlying one is. -/
theorem isEqToHom_core_iff {x y : Core A} {u : x ⟶ y} :
    IsEqToHom u ↔ IsEqToHom u.iso.hom := by
  refine ⟨fun ⟨h, hu⟩ ↦ ?_, fun ⟨h, hu⟩ ↦ ?_⟩
  · subst h
    exact ⟨rfl, congrArg (fun v ↦ v.iso.hom) hu⟩
  · obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain rfl : x = y := h
    exact ⟨rfl, Core.hom_ext hu⟩

end Transport

/-- Isomorphisms at the objects of a chain that are identities under some functors and prescribed
under others give one of the chain with the same properties. -/
theorem exists_lift_coreChains {A B : Type w} [Category.{w} A] [Category.{w} B] {J L : Type}
    {C : L → Type w} [∀ l, Category.{w} (C l)] (F : J → A ⥤ B) (E : ∀ l, A ⥤ C l) {n : ℕ}
    (x : Core (ComposableArrows A n)) (y : J → Core (ComposableArrows B n))
    (e : ∀ j, ((F j).mapComposableArrows n).core.obj x ≅ y j)
    (H : ∀ i, ∃ (x' : A) (u : x.of.obj i ≅ x'), (∀ l, IsEqToHom ((E l).map u.hom)) ∧
      ∀ j, ∃ h : (F j).obj x' = (y j).of.obj i,
        (F j).map u.hom ≫ eqToHom h = (e j).hom.iso.hom.app i) :
    ∃ (x' : Core (ComposableArrows A n)) (u : x ≅ x'),
      (∀ l, IsEqToHom (((E l).mapComposableArrows n).core.map u.hom)) ∧
        ∀ j, ∃ h : ((F j).mapComposableArrows n).core.obj x' = y j,
          ((F j).mapComposableArrows n).core.map u.hom ≫ eqToHom h = (e j).hom := by
  choose x' u hE hF using H
  let v : x ≅ (⟨x.of.copyObj x' u⟩ : Core (ComposableArrows A n)) :=
    Core.isoMk (x.of.isoCopyObj x' u)
  refine ⟨_, v, fun l ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun i ↦ hE i l), fun j ↦ ?_⟩
  obtain ⟨h, hh⟩ : IsEqToHom ((e j).inv ≫ ((F j).mapComposableArrows n).core.map v.hom) := by
    refine isEqToHom_core_iff.2 (IsEqToHom.of_app fun i ↦ ?_)
    obtain ⟨h, hh⟩ := hF i j
    refine ⟨h.symm, ?_⟩
    have key : ∀ {P Q R : B} (a : P ⟶ Q) (b : Q ⟶ R) (h : R = P) (c : Q ⟶ P),
        b ≫ eqToHom h = c → a ≫ c = 𝟙 P → a ≫ b = eqToHom h.symm := by
      rintro P Q _ a b rfl c hb hc
      rw [eqToHom_refl, Category.comp_id] at hb
      rw [hb, hc, eqToHom_refl]
    exact key _ _ h _ hh (congrArg (fun w ↦ w.iso.hom.app i) (e j).inv_hom_id)
  refine ⟨h.symm, ?_⟩
  rw [comp_eqToHom_iff, ← hh, Iso.hom_inv_id_assoc]

namespace GroupoidNerve

variable {A B : Type w} [Category.{w} A] [Category.{w} B]

/-- The edge of a simplex of dimension one. -/
abbrev edgeHom (σ : ComposableArrows A 1) : σ.obj 0 ⟶ σ.obj 1 :=
  σ.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

/-- An edge is degenerate exactly when its arrow is an identity up to equality of its ends. -/
theorem eq_const_iff (σ : ComposableArrows A 1) {c : A} :
    (nerve A).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ c) = σ ↔
      σ.obj 0 = c ∧ IsEqToHom (edgeHom σ) := by
  refine ⟨fun h ↦ ?_, fun ⟨h₀, h₁, he⟩ ↦ ?_⟩
  · subst h
    exact ⟨rfl, rfl, rfl⟩
  · refine ComposableArrows.ext₁ h₀.symm (h₁.symm.trans h₀).symm (Eq.symm ?_)
    change eqToHom _ ≫ σ.map _ ≫ eqToHom _ = 𝟙 c
    rw [show σ.map _ = eqToHom h₁ from he]
    exact eqToHom_loop (A := A) _ _ _

/-- A simplex all of whose arrows are identities up to equalities is degenerate on a vertex. -/
theorem eq_const_of_edges {l : ℕ} (σ : ComposableArrows A l)
    (h : ∀ {a b : Fin (l + 1)} (hab : a ≤ b), IsEqToHom (σ.map (homOfLE hab))) :
    (nerve A).map (SimplexCategory.const ⦋l⦌ ⦋0⦌ 0).op
      (ComposableArrows.mk₀ (σ.obj 0)) = σ := by
  have h₀ : ∀ a, σ.obj 0 = σ.obj a := fun a ↦ (h (Fin.zero_le a)).choose
  refine CategoryTheory.Functor.ext h₀ fun a b f ↦ ?_
  obtain ⟨⟨hab⟩⟩ := f
  obtain ⟨hab', he⟩ := h hab
  change 𝟙 (σ.obj 0) = eqToHom _ ≫ σ.map (homOfLE hab) ≫ eqToHom _
  rw [he]
  exact (eqToHom_loop (A := A) _ _ _).symm

variable {S : SSet.{w}} (ι : S ⟶ nerve A)

/-- The arrow of the image of an edge of a simplicial set. -/
abbrev imageEdge (s : S _⦋1⦌) :
    (ι.app (op ⦋1⦌) s : ComposableArrows A 1).obj 0 ⟶
      (ι.app (op ⦋1⦌) s : ComposableArrows A 1).obj 1 :=
  edgeHom (ι.app (op ⦋1⦌) s)

/-- A simplicial set inside a nerve whose edges are identities up to equalities is discrete: every
simplex is the degeneracy of its first vertex. -/
theorem eq_degenerate_of_edges (hι : ∀ l, Function.Injective (ι.app l))
    (he : ∀ s : S _⦋1⦌, IsEqToHom (imageEdge ι s)) {l : ℕ} (s : S _⦋l⦌) :
    S.map (SimplexCategory.const ⦋l⦌ ⦋0⦌ 0).op
      (S.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op s) = s := by
  refine hι _ ?_
  let σ : ComposableArrows A l := ι.app (op ⦋l⦌) s
  have hσ : ∀ {a b : Fin (l + 1)} (hab : a ≤ b), IsEqToHom (σ.map (homOfLE hab)) := by
    intro a b hab
    have h := he (S.map (SimplexCategory.mkOfLe a b hab).op s)
    unfold imageEdge at h
    rwa [NatTrans.naturality_apply] at h
  refine Eq.trans ?_ (eq_const_of_edges σ hσ)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg _ (ComposableArrows.ext₀ rfl)

/-- A discrete simplicial set has its vertices as components, and each of them is contractible. -/
theorem bijective_π₀_mk_of_edges (hι : ∀ l, Function.Injective (ι.app l))
    (he : ∀ s : S _⦋1⦌, IsEqToHom (imageEdge ι s)) :
    Function.Bijective (SSet.π₀.mk : S _⦋0⦌ → SSet.π₀ S) := by
  refine ⟨fun x y h ↦ ?_, SSet.π₀.mk_surjective⟩
  refine congrArg (SSet.π₀.lift (X := S) (T := S _⦋0⦌) id fun x₀ x₁ e ↦ ?_) h
  have h := eq_degenerate_of_edges ι hι he e.edge
  have key : ∀ i : Fin 2, S.map (SimplexCategory.δ i).op e.edge =
      S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge := fun i ↦ by
    conv_lhs => rw [← h]
    rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌)]
    simp
  exact (show x₀ = S.map (SimplexCategory.δ 1).op e.edge from e.src_eq.symm).trans
    (((key 1).trans (key 0).symm).trans e.tgt_eq)

/-- Each component of a discrete simplicial set is contractible. -/
theorem isWeakEquivalence_terminal_component (hι : ∀ l, Function.Injective (ι.app l))
    (he : ∀ s : S _⦋1⦌, IsEqToHom (imageEdge ι s)) (x : S _⦋0⦌) :
    IsWeakEquivalence
      (terminal.from (componentsSubcomplex S {SSet.π₀.mk x} : SSet.{w})) := by
  let K : SSet.{w} := componentsSubcomplex S {SSet.π₀.mk x}
  have hu : ∀ l, Nonempty (Unique (K.obj l)) := by
    intro l
    induction l using Opposite.rec with | _ l =>
    induction l using SimplexCategory.rec with | _ l =>
    have hv : ∀ s : K.obj (op ⦋l⦌), S.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op s.1 = x :=
      fun s ↦ (bijective_π₀_mk_of_edges ι hι he).1 (s.2 0)
    refine ⟨{ default := ⟨S.map (SimplexCategory.const ⦋l⦌ ⦋0⦌ 0).op x, fun i ↦ ?_⟩,
              uniq := fun s ↦ Subtype.ext ?_ }⟩
    · rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌)]
      simp
    · rw [← eq_degenerate_of_edges ι hι he s.1, hv]
  have : IsTerminal K := IsTerminal.ofUniqueHom
    (fun Y ↦ { app := fun l ↦ TypeCat.ofHom fun _ ↦ (hu l).some.default
               naturality := fun l l' g ↦ by
                 ext y
                 exact ((hu l').some.uniq _).trans ((hu l').some.uniq _).symm })
    fun Y g ↦ by
      ext l y
      exact (hu l).some.uniq _
  have h : IsIso (terminal.from K) := isIso_of_isTerminal this terminalIsTerminal _
  exact @IsWeakEquivalence.of_isIso _ _ _ h

end GroupoidNerve

open GroupoidNerve

section Fibration

variable {S T : SSet.{w}} {B : Type w} [Category.{w} B] [IsGroupoid B] (ιT : T ⟶ nerve B)

/-- A map from a Kan complex to a product of two simplicial sets inside the nerve of a groupoid
is a Kan fibration when edges lift. -/
theorem fibration_lift_of_edges [SSet.KanComplex S] (hT : ∀ l, Function.Injective (ιT.app l))
    (p : Fin 2 → (S ⟶ T))
    (H : ∀ (k : Fin 2) (s : S _⦋0⦌) (β : Fin 2 → T _⦋1⦌),
      (∀ j, T.δ k (β j) = (p j).app _ s) →
        ∃ α : S _⦋1⦌, S.δ k α = s ∧ ∀ j, (p j).app _ α = β j) :
    Fibration (lift (p 0) (p 1)) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  let w : Fin 2 → ((Δ[n + 1] : SSet.{w}) ⟶ T) := ![v ≫ fst _ _, v ≫ snd _ _]
  have hw : ∀ k (hk : k ≠ i) j, SSet.horn.ι i k hk ≫ u ≫ p j =
      SSet.stdSimplex.δ k ≫ w j := fun k hk j ↦ by
    rw [← SSet.horn.ι_ι_assoc i k hk]
    fin_cases j
    · simpa [w] using congrArg (SSet.horn.ι i k hk ≫ · ≫ fst _ _) sq.w
    · simpa [w] using congrArg (SSet.horn.ι i k hk ≫ · ≫ snd _ _) sq.w
  suffices ∃ σ : S _⦋n + 1⦌, (∀ k (hk : k ≠ i),
      SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm σ = SSet.horn.ι i k hk ≫ u) ∧
        ∀ j, (p j).app _ σ = SSet.yonedaEquiv (w j) by
    obtain ⟨σ, hσ, hσ'⟩ := this
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm σ, fac_left := SSet.horn.hom_ext' fun k hk ↦ ?_,
               fac_right := ?_ }⟩⟩
    · rw [SSet.horn.ι_ι_assoc, hσ k hk]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
          ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (hσ' 0)))
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
          ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (hσ' 1)))
  have hv : ∀ k (hk : k ≠ i) j, T.δ k (SSet.yonedaEquiv (w j)) =
      (p j).app _ (SSet.yonedaEquiv (SSet.horn.ι i k hk ≫ u)) := fun k hk j ↦ by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← hw k hk j, ← SSet.yonedaEquiv_comp,
      Category.assoc]
  cases n with
  | zero =>
    obtain ⟨k, hk⟩ := exists_ne i
    obtain ⟨α, hα, hp⟩ := H k (SSet.yonedaEquiv (SSet.horn.ι i k hk ≫ u))
      (fun j ↦ SSet.yonedaEquiv (w j)) (hv k hk)
    refine ⟨α, fun k' hk' ↦ ?_, hp⟩
    obtain rfl : k' = k := by omega
    exact SSet.yonedaEquiv.injective ((SSet.stdSimplex.yonedaEquiv_δ_comp _ k').trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans hα))
  | succ n =>
    obtain ⟨φ, hφ⟩ := (SSet.horn.IsCompatible.of_hom u).exists_lift_of_kanComplex
    refine ⟨SSet.yonedaEquiv φ, fun k hk ↦ by rw [Equiv.symm_apply_apply]; exact hφ k hk,
      fun j ↦ hT _ (GroupoidNerve.ext_of_horn i fun k hk ↦ ?_)⟩
    have nat : ∀ t : T _⦋n + 2⦌, (nerve B).δ k (ιT.app _ t) = ιT.app _ (T.δ k t) := fun t ↦
      (NatTrans.naturality_apply ιT (SimplexCategory.δ k).op t).symm
    refine (nat _).trans (Eq.trans ?_ (nat _).symm)
    rw [hv k hk j, ← hφ k hk, SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg _ (NatTrans.naturality_apply (p j) (SimplexCategory.δ k).op _).symm

variable {A : Type w} [Category.{w} A] (ιS : S ⟶ nerve A)

/-- A map from a Kan complex inside the nerve of a category to a product of two simplicial sets
inside the nerve of a groupoid is a Kan fibration when the isomorphisms carried by their edges
lift. -/
theorem fibration_lift_of_isos [SSet.KanComplex S] (hS : ∀ l, Function.Injective (ιS.app l))
    (hT : ∀ l, Function.Injective (ιT.app l)) (p : Fin 2 → (S ⟶ T)) (F : Fin 2 → A ⥤ B)
    (hp : ∀ j, p j ≫ ιT = ιS ≫ nerveMap (F j)) (W : ∀ {x y : A}, (x ⟶ y) → Prop)
    (Q : ∀ {x y : B}, (x ⟶ y) → Prop) (hQ : ∀ β : T _⦋1⦌, Q (imageEdge ιT β))
    (hQc : ∀ {x y z : B} (h : x = y) (u : y ⟶ z), Q u → Q (eqToHom h ≫ u))
    (hQi : ∀ {x y : B} (e : x ≅ y), Q e.hom → Q e.inv)
    (hW : ∀ {x y : A} (e : x ≅ y), W e.hom → W e.inv)
    (hSE : ∀ (s : S _⦋0⦌) (σ : ComposableArrows A 1),
      (σ.obj 0 = (ιS.app (op ⦋0⦌) s : ComposableArrows A 0).obj 0 ∨
        σ.obj 1 = (ιS.app (op ⦋0⦌) s : ComposableArrows A 0).obj 0) →
      W (edgeHom σ) → ∃ α, ιS.app (op ⦋1⦌) α = σ)
    (H : ∀ (s : S _⦋0⦌) (y : Fin 2 → B)
      (e : ∀ j, (F j).obj ((ιS.app (op ⦋0⦌) s : ComposableArrows A 0).obj 0) ≅ y j),
      (∀ j, Q (e j).hom) →
        ∃ (x' : A) (u : (ιS.app (op ⦋0⦌) s : ComposableArrows A 0).obj 0 ≅ x'),
          W u.hom ∧ ∀ j, ∃ h : (F j).obj x' = y j, (F j).map u.hom ≫ eqToHom h = (e j).hom) :
    Fibration (lift (p 0) (p 1)) := by
  refine fibration_lift_of_edges ιT hT p fun k s β hβ ↦ ?_
  let x : A := (ιS.app (op ⦋0⦌) s : ComposableArrows A 0).obj 0
  let b : Fin 2 → ComposableArrows B 1 := fun j ↦ ιT.app _ (β j)
  have hb : ∀ j, (b j).obj (k.succAbove 0) = (F j).obj x := fun j ↦ by
    have e := congrArg (ιT.app (op ⦋0⦌)) (hβ j)
    rw [show ιT.app (op ⦋0⦌) (T.δ k (β j)) = (nerve B).δ k (b j) from
      NatTrans.naturality_apply ιT (SimplexCategory.δ k).op _,
      show ιT.app (op ⦋0⦌) ((p j).app _ s) = (nerveMap (F j)).app _ (ιS.app _ s) from
        ConcreteCategory.congr_hom (NatTrans.congr_app (hp j) _) s] at e
    exact congrArg (fun t : ComposableArrows B 0 ↦ t.obj 0) e
  suffices ∃ σ : ComposableArrows A 1, σ.obj (k.succAbove 0) = x ∧
      W (edgeHom σ) ∧ ∀ j, (σ ⋙ F j : ComposableArrows B 1) = b j by
    obtain ⟨σ, hk, hE, hF⟩ := this
    obtain ⟨α, hα⟩ := hSE s σ (by fin_cases k; exacts [Or.inr hk, Or.inl hk]) hE
    refine ⟨α, hS _ ?_, fun j ↦ hT _ ?_⟩
    · rw [show ιS.app (op ⦋0⦌) (S.δ k α) = (nerve A).δ k (ιS.app _ α) from
        NatTrans.naturality_apply ιS (SimplexCategory.δ k).op _, hα]
      exact ComposableArrows.ext₀ hk
    · rw [show ιT.app (op ⦋1⦌) ((p j).app _ α) = (nerveMap (F j)).app _ (ιS.app _ α) from
        ConcreteCategory.congr_hom (NatTrans.congr_app (hp j) _) α, hα]
      exact hF j
  have hi : ∀ j, IsIso (edgeHom (b j)) := fun j ↦ IsGroupoid.all_isIso _
  let bi : ∀ j, (b j).obj 0 ≅ (b j).obj 1 := fun j ↦ @asIso _ _ _ _ _ (hi j)
  fin_cases k
  · obtain ⟨x', u, hu, hF⟩ := H s (fun j ↦ (b j).obj 0)
      (fun j ↦ eqToIso (hb j).symm ≪≫ (bi j).symm) fun j ↦
        hQc (hb j).symm _ (hQi (bi j) (hQ (β j)))
    refine ⟨ComposableArrows.mk₁ u.inv, rfl, hW u hu, fun j ↦ ?_⟩
    refine ComposableArrows.ext₁ (hF j).choose (hb j).symm ?_
    have key : ∀ {P Q X Y : B} (g : P ≅ Q) (f : X ≅ Y) (hP : P = Y) (hQ : Q = X),
        g.hom ≫ eqToHom hQ = eqToHom hP ≫ f.inv →
          g.inv = eqToHom hQ ≫ f.hom ≫ eqToHom hP.symm := by
      rintro P Q _ _ g f rfl rfl hg
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hg ⊢
      rw [← cancel_epi g.hom, Iso.hom_inv_id, hg, Iso.inv_hom_id]
    exact key ((F j).mapIso u) (bi j) (hb j).symm (hF j).choose (hF j).choose_spec
  · obtain ⟨x', u, hu, hF⟩ := H s (fun j ↦ (b j).obj 1)
      (fun j ↦ eqToIso (hb j).symm ≪≫ bi j) fun j ↦
        hQc (hb j).symm _ (hQ (β j))
    refine ⟨ComposableArrows.mk₁ u.hom, rfl, hu, fun j ↦ ?_⟩
    refine ComposableArrows.ext₁ (hb j).symm (hF j).choose ?_
    have key : ∀ {P Q X Y : B} (g : P ⟶ Q) (f : X ⟶ Y) (hP : P = X) (hQ : Q = Y),
        g ≫ eqToHom hQ = eqToHom hP ≫ f → g = eqToHom hP ≫ f ≫ eqToHom hQ.symm := by
      rintro P Q _ _ g f rfl rfl hg
      simpa using hg
    exact key ((F j).map u.hom) _ (hb j).symm (hF j).choose (hF j).choose_spec

end Fibration

end BraidedDualizability.BrTensModel.Universe
