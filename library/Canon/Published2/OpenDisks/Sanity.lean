/-
Tests of the functor of an algebra over the open disks.
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.Btop
import Canon.Lemmas.Links2.DiskOpens
import Canon.Published2.OpenDisks
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests: the functor of an algebra over the open disks

* There is one operation from a family of disks to a disk if they are pairwise disjoint and lie in
  it, and none otherwise.  The families of disks and their morphisms are those of the library's
  operad `Topology.OpenDisk.Tensor`.
* The union of the pairwise disjoint disks `W₁, …, Wₖ` goes to `A(W₁) ⊗ ⋯ ⊗ A(Wₖ)`, and an inclusion
  of unions goes to the morphism of the algebra.
* An example in which disjointness matters: the partial functions on the disks.
* A constant functor with another value than the unit does not come from an algebra.
-/

namespace Published2.OpenDisks.Test

universe v w u

open CategoryTheory Function MonoidalCategory TopologicalSpace

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

section Families

/-- There is an operation from a family of disks to one disk exactly if they are pairwise disjoint
and lie in it. -/
theorem nonempty_hom_iff (X Y : OpenDisks n M) [Unique Y.index] :
    Nonempty (X ⟶ Y) ↔ Pairwise (onFun Disjoint X.disk) ∧ ∀ i, X.disk i ≤ Y.disk default :=
  ⟨fun ⟨f⟩ => ⟨fun i j h => f.2.2 i j h (Subsingleton.elim _ _), fun i =>
    Unique.default_eq (f.1 i) ▸ f.2.1 i⟩,
    fun h => ⟨⟨fun _ => default, h.2, fun _ _ hij _ => h.1 hij⟩⟩⟩

/-- The disks are not empty. -/
theorem exists_mem (X : OpenDisks n M) (i : X.index) : ∃ x, x ∈ X.disk i :=
  (X.2 i).2.elim fun e => ⟨_, (e.symm 0).2⟩

/-- There is at most one morphism to a family of pairwise disjoint disks. -/
theorem hom_eq {X Y : OpenDisks n M} (hY : Pairwise (onFun Disjoint Y.disk)) (f g : X ⟶ Y) :
    f = g := by
  ext i
  obtain ⟨x, hx⟩ := exists_mem X i
  by_contra h
  exact Set.disjoint_left.1 (Opens.coe_disjoint.2 (hY h)) (f.2.1 i hx) (g.2.1 i hx)

/-- The disks of a union are pairwise disjoint. -/
theorem pairwise_disjoint (U : DiskOpens.diskUnions n M) :
    Pairwise (onFun Disjoint ((components n M).obj U).disk) := fun c d h =>
  Opens.coe_disjoint.1 <| Set.disjoint_left.2 <| by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl : y = x := Subtype.ext hxy
    exact h (hx.symm.trans hy)

/-- A union is the union of its disks. -/
theorem iSup_disk (U : DiskOpens.diskUnions n M) : ⨆ c, ((components n M).obj U).disk c = U.1 := by
  ext x
  simp only [Opens.coe_iSup, Set.mem_iUnion]
  constructor
  · rintro ⟨c, y, -, rfl⟩
    exact y.2
  · exact fun hx => ⟨_, ⟨x, hx⟩, rfl, rfl⟩

/-- If the union of pairwise disjoint disks lies in the union of pairwise disjoint disks, there is a
morphism of families. -/
theorem nonempty_hom {X Y : OpenDisks n M} (hX : Pairwise (onFun Disjoint X.disk))
    (hY : Pairwise (onFun Disjoint Y.disk)) (h : ⨆ i, X.disk i ≤ ⨆ j, Y.disk j) :
    Nonempty (X ⟶ Y) := by
  have key (i : X.index) : ∃ j, X.disk i ≤ Y.disk j := by
    obtain ⟨x, hx⟩ := exists_mem X i
    obtain ⟨e⟩ := (X.2 i).2
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (h (Opens.mem_iSup.2 ⟨i, hx⟩))
    have : ConnectedSpace (X.disk i) := e.symm.surjective.connectedSpace e.symm.continuous
    refine ⟨j, (isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_left_of_subset_union
      (Y.disk j).isOpen (⨆ k : {k // k ≠ j}, Y.disk k).isOpen ?_ (fun y hy => ?_) ⟨x, hx, hj⟩⟩
    · exact Opens.coe_disjoint.2 (disjoint_iSup_iff.2 fun k => hY k.2.symm)
    · obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (h (Opens.mem_iSup.2 ⟨i, hy⟩))
      rcases eq_or_ne k j with rfl | hkj
      · exact Or.inl hk
      · exact Or.inr (Opens.mem_iSup.2 ⟨⟨k, hkj⟩, hk⟩)
  choose f hf using key
  exact ⟨⟨f, hf, fun i j hij _ => hX hij⟩⟩

/-- A family of pairwise disjoint disks is the family of the disks of its union. -/
theorem nonempty_components_iso {X : OpenDisks n M} (hX : Pairwise (onFun Disjoint X.disk))
    {U : DiskOpens.diskUnions n M} (hU : ⨆ i, X.disk i = U.1) :
    Nonempty ((components n M).obj U ≅ X) := by
  obtain ⟨f⟩ := nonempty_hom (pairwise_disjoint U) hX ((iSup_disk U).trans hU.symm).le
  obtain ⟨g⟩ := nonempty_hom hX (pairwise_disjoint U) (hU.trans (iSup_disk U).symm).le
  exact ⟨⟨f, g, hom_eq (pairwise_disjoint U) _ _, hom_eq hX _ _⟩⟩

end Families

section Diagram

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  (A : OpenDisks n M ⥤ V) [A.Braided]

/-- The value at the union of pairwise disjoint disks is that of the algebra at the family of these
disks, and an inclusion of unions goes to the morphism of the algebra. -/
theorem exists_iso {X Y : OpenDisks n M} (hX : Pairwise (onFun Disjoint X.disk))
    (hY : Pairwise (onFun Disjoint Y.disk)) {U U' : DiskOpens.diskUnions n M}
    (hU : ⨆ i, X.disk i = U.1) (hU' : ⨆ i, Y.disk i = U'.1) (h : U ⟶ U') (f : X ⟶ Y) :
    ∃ (e : (diagram A).obj U ≅ A.obj X) (e' : (diagram A).obj U' ≅ A.obj Y),
      (diagram A).map h ≫ e'.hom = e.hom ≫ A.map f := by
  obtain ⟨e⟩ := nonempty_components_iso hX hU
  obtain ⟨e'⟩ := nonempty_components_iso hY hU'
  refine ⟨A.mapIso e, A.mapIso e', ?_⟩
  exact (A.map_comp _ _).symm.trans
    ((congrArg A.map (hom_eq hY _ _)).trans (A.map_comp e.hom f))

/-- The family with one disk. -/
def single (W : Opens M) (hW : Nonempty (W ≃ₜ EuclideanSpace ℝ (Fin n))) : OpenDisks n M :=
  mk PUnit (fun _ => W) fun _ => hW

/-- The disks `W₁, …, Wₖ` as a family. -/
def ofFn {k : ℕ} (W : Fin k → Opens M) (hW : ∀ i, Nonempty (W i ≃ₜ EuclideanSpace ℝ (Fin n))) :
    OpenDisks n M :=
  mk (ULift (Fin k)) (fun i => W i.down) fun i => hW i.down

/-- The algebra sends the family `W₁, …, Wₖ` to the tensor product of its values at these disks. -/
theorem nonempty_ofFn_iso {k : ℕ} (W : Fin k → Opens M)
    (hW : ∀ i, Nonempty (W i ≃ₜ EuclideanSpace ℝ (Fin n))) :
    Nonempty (A.obj (ofFn W hW) ≅
      (List.ofFn fun i => A.obj (single (W i) (hW i))).foldr (· ⊗ ·) (𝟙_ V)) := by
  induction k with
  | zero =>
    let E : ofFn W hW ≅ 𝟙_ _ := isoMk (Equiv.equivOfIsEmpty (ULift (Fin 0)) PEmpty) fun i =>
      i.down.elim0
    exact ⟨A.mapIso E ≪≫ (Functor.Monoidal.εIso A).symm⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih (fun i => W i.succ) fun i => hW i.succ
    let E : single (W 0) (hW 0) ⊗ ofFn (fun i => W i.succ) (fun i => hW i.succ) ≅ ofFn W hW := isoMk
      { toFun := Sum.elim (fun _ => ⟨0⟩) fun i => ⟨i.down.succ⟩
        invFun i := Fin.cases (Sum.inl ⟨⟩) (fun i => Sum.inr ⟨i⟩) i.down
        left_inv := Sum.rec (fun _ => rfl) fun _ => rfl
        right_inv := by rintro ⟨i⟩; cases i using Fin.cases <;> rfl }
      (Sum.rec (fun _ => rfl) fun _ => rfl)
    rw [List.ofFn_succ, List.foldr_cons]
    exact ⟨A.mapIso E.symm ≪≫ (Functor.Monoidal.μIso A _ _).symm ≪≫ whiskerLeftIso _ e⟩

/-- **The formula for the functor.**  The union of the pairwise disjoint disks `W₁, …, Wₖ` goes to
`A(W₁) ⊗ ⋯ ⊗ A(Wₖ)`. -/
theorem nonempty_iso_tensor {k : ℕ} {W : Fin k → Opens M} (hd : Pairwise (onFun Disjoint W))
    (hW : ∀ i, Nonempty (W i ≃ₜ EuclideanSpace ℝ (Fin n))) {U : DiskOpens.diskUnions n M}
    (hU : ⨆ i, W i = U.1) : Nonempty ((diagram A).obj U ≅
      (List.ofFn fun i => A.obj (single (W i) (hW i))).foldr (· ⊗ ·) (𝟙_ V)) := by
  obtain ⟨e⟩ := nonempty_components_iso (X := ofFn W hW) (hd.comp_of_injective ULift.down_injective)
    ((Equiv.ulift.iSup_comp (g := W)).trans hU)
  obtain ⟨e'⟩ := nonempty_ofFn_iso A W hW
  exact ⟨A.mapIso e ≪≫ e'⟩

/-- A constant functor with a value of two elements does not come from an algebra, because the value
at the empty union has to be the unit. -/
theorem isEmpty_const_iso (A : OpenDisks n M ⥤ Type u) [A.Braided] :
    IsEmpty (diagram A ≅ (Functor.const _).obj (ULift Bool)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e'⟩ := nonempty_iso_tensor A (W := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (U := ⟨⊥, DiskOpens.bot_mem_diskUnions⟩) (by simp)
  have : Subsingleton (ULift.{u} Bool) :=
    @Equiv.subsingleton _ _ ((e.app _).symm ≪≫ e').toEquiv
      (inferInstanceAs (Subsingleton PUnit.{u + 1}))
  exact absurd (Subsingleton.elim (ULift.up.{u} true) (ULift.up false)) (by simp)

end Diagram

section Operad

/-- The family of the disks in a list of disks, an object of the library's operad of disks. -/
def ofTensor (X : Topology.OpenDisk.Tensor n M) : OpenDisks n M :=
  mk (ULift (Fin X.obj.len)) (fun i => ⟨(X.obj.obj i.down).1, (X.obj.obj i.down).2.1⟩)
    fun i => (X.obj.obj i.down).2.2

/-- Every family comes from a list. -/
theorem exists_ofTensor_iso (X : OpenDisks n M) : ∃ Y, Nonempty (ofTensor Y ≅ X) := by
  have := X.1.2
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin X.index
  exact ⟨⟨⟨k, fun i => ⟨X.disk (e.symm i), (X.disk (e.symm i)).isOpen,
    (X.2 _).2⟩⟩⟩, ⟨isoMk (Equiv.ulift.trans e.symm) fun _ => rfl⟩⟩

/-- A morphism of families is a morphism of lists that drops no disk. -/
theorem existsUnique_hom {X Y : Topology.OpenDisk.Tensor n M} (g : ofTensor X ⟶ ofTensor Y) :
    ∃! f : X ⟶ Y, ∀ a, ∃ e, f.hom a = some ⟨(g.1 ⟨a⟩).down, e⟩ := by
  refine ⟨⟨fun a => some ⟨(g.1 ⟨a⟩).down, homOfLE (g.2.1 ⟨a⟩)⟩, fun a j e _ =>
    Set.inclusion_injective (leOfHom e), ?_⟩, fun a => ⟨_, rfl⟩, fun f hf =>
      WideSubcategory.hom_ext _ (funext fun a => (hf a).choose_spec)⟩
  intro a b j e e' hab ha hb
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (Option.some.inj ha)
  obtain ⟨hj, -⟩ := Sigma.mk.inj_iff.1 (Option.some.inj hb)
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact Set.disjoint_left.1 (Opens.coe_disjoint.2 (g.2.2 ⟨a⟩ ⟨b⟩
    (fun h => hab (congrArg ULift.down h)) (ULift.down_injective hj.symm))) x.2
      (congrArg Subtype.val hy ▸ y.2)

/-- Every morphism of lists that drops no disk is a morphism of families. -/
theorem exists_hom {X Y : Topology.OpenDisk.Tensor n M} (f : X ⟶ Y) (hf : ∀ a, f.hom a ≠ none) :
    ∃ g : ofTensor X ⟶ ofTensor Y, ∀ a, ∃ e, f.hom a = some ⟨(g.1 ⟨a⟩).down, e⟩ := by
  choose j hj using fun a => Option.ne_none_iff_exists'.1 (hf a)
  have key {a b : Fin X.obj.len} {j j' : Fin Y.obj.len} {e : X.obj.obj a ⟶ Y.obj.obj j}
      {e' : X.obj.obj b ⟶ Y.obj.obj j'} (hab : a ≠ b) (h : j = j') (ha : f.hom a = some ⟨j, e⟩)
      (hb : f.hom b = some ⟨j', e'⟩) : Disjoint (X.obj.obj a).1 (X.obj.obj b).1 := by
    subst h
    exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (f.2.2 a b j e e' hab ha hb)
      ⟨⟨x, hx⟩, rfl⟩ ⟨⟨x, hx'⟩, rfl⟩
  exact ⟨⟨fun i => ⟨(j i.down).1⟩, fun i => leOfHom (j i.down).2, fun a b hab h =>
    Opens.coe_disjoint.1 (key (fun h => hab (ULift.down_injective h)) (congrArg ULift.down h)
      (hj _) (hj _))⟩, fun a => ⟨(j a).2, hj a⟩⟩

end Operad

section PartialFunctions

variable {N : Type u}

/-- The partial functions on the open set `W` with values in `N`, given by their graphs. -/
def PartialMap (N : Type u) (W : Opens M) : Type u :=
  {s : Set (M × N) // (∀ p ∈ s, p.1 ∈ W) ∧ ∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 → p = q}

/-- The partial functions on the disks of one family give partial functions on the disks of the
other.  On a disk this is the union of the partial functions on the disks in it. -/
def glue {X Y : OpenDisks n M} (f : X ⟶ Y) (s : ∀ i, PartialMap N (X.disk i)) (j : Y.index) :
    PartialMap N (Y.disk j) :=
  ⟨{p | ∃ i, f.1 i = j ∧ p ∈ (s i).1}, by
    rintro p ⟨i, rfl, hp⟩
    exact f.2.1 i ((s i).2.1 p hp), by
    rintro p ⟨i, rfl, hp⟩ q ⟨k, hk, hq⟩ hpq
    obtain rfl : i = k := by
      by_contra hik
      exact Set.disjoint_left.1 (Opens.coe_disjoint.2 (f.2.2 i k hik hk.symm))
        ((s i).2.1 p hp) (hpq ▸ (s k).2.1 q hq)
    exact (s i).2.2 p hp q hq hpq⟩

/-- A criterion for the result. -/
theorem glue_eq {X Y : OpenDisks n M} {f : X ⟶ Y} {s : ∀ i, PartialMap N (X.disk i)}
    {t : ∀ j, PartialMap N (Y.disk j)}
    (h : ∀ j p, (∃ i, f.1 i = j ∧ p ∈ (s i).1) ↔ p ∈ (t j).1) : glue f s = t :=
  funext fun j => Subtype.ext (Set.ext (h j))

/-- The identity changes nothing. -/
theorem glue_id {X : OpenDisks n M} (s : ∀ i, PartialMap N (X.disk i)) : glue (𝟙 X) s = s :=
  glue_eq fun j p => ⟨by rintro ⟨_, rfl, h⟩; exact h, fun h => ⟨j, rfl, h⟩⟩

/-- An isomorphism renames the disks. -/
theorem glue_isoMk {X Y : OpenDisks n M} (e : X.index ≃ Y.index)
    (h : ∀ i, Y.disk (e i) = X.disk i) (s : ∀ i, PartialMap N (X.disk i))
    (t : ∀ i, PartialMap N (Y.disk i)) (hst : ∀ i, (s i).1 = (t (e i)).1) :
    glue (isoMk e h).hom s = t := by
  refine glue_eq fun j p => ⟨?_, fun hp => ⟨e.symm j, e.apply_symm_apply j, ?_⟩⟩
  · rintro ⟨i, rfl, hp⟩
    exact hst i ▸ hp
  · rw [hst, e.apply_symm_apply]
    exact hp

/-- Partial functions on the disks of two families together. -/
def pair {X Y : OpenDisks n M}
    (s : (∀ i, PartialMap N (X.disk i)) × ∀ i, PartialMap N (Y.disk i)) :
    ∀ i, PartialMap N ((X ⊗ Y).disk i) :=
  Sum.rec s.1 s.2

/-- Two morphisms together act separately. -/
theorem glue_pair {X X' Y Y' : OpenDisks n M} (f : X ⟶ X') (g : Y ⟶ Y')
    (s : (∀ i, PartialMap N (X.disk i)) × ∀ i, PartialMap N (Y.disk i)) :
    glue (f ⊗ₘ g) (pair s) = pair (glue f s.1, glue g s.2) := by
  refine glue_eq ?_
  rintro (j | j) p
  · refine ⟨?_, fun ⟨i, hi, h⟩ => ⟨Sum.inl i, congrArg Sum.inl hi, h⟩⟩
    rintro ⟨i | i, hi, h⟩
    exacts [⟨i, Sum.inl_injective hi, h⟩, nomatch hi]
  · refine ⟨?_, fun ⟨i, hi, h⟩ => ⟨Sum.inr i, congrArg Sum.inr hi, h⟩⟩
    rintro ⟨i | i, hi, h⟩
    exacts [(nomatch hi), ⟨i, Sum.inr_injective hi, h⟩]

/-- The **partial functions** with values in `N` as an algebra over the disks.  The product of
partial functions on disjoint disks is their union; for disks that meet there is none. -/
def partialMaps (n : ℕ) (M N : Type u) [TopologicalSpace M] : OpenDisks n M ⥤ Type u where
  obj X := ∀ i, PartialMap N (X.disk i)
  map f := ↾glue f
  map_id X := ConcreteCategory.hom_ext _ _ glue_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s => glue_eq fun j p =>
    ⟨by rintro ⟨i, rfl, h⟩; exact ⟨_, rfl, i, rfl, h⟩,
      by rintro ⟨_, rfl, i, rfl, h⟩; exact ⟨i, rfl, h⟩⟩

/-- They are a symmetric monoidal functor. -/
local instance : (partialMaps n M N).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Equiv.toIso ⟨fun _ => nofun, fun _ => ⟨⟩, fun _ => rfl, fun _ => funext nofun⟩
      μIso X Y := Equiv.toIso
        { toFun := pair
          invFun s := (fun i => s (.inl i), fun i => s (.inr i))
          left_inv _ := rfl
          right_inv _ := funext (Sum.rec (fun _ => rfl) fun _ => rfl) }
      μIso_hom_natural_left f X' := ConcreteCategory.hom_ext _ _ fun s =>
        ((glue_pair f (𝟙 X') s).trans (congrArg (fun t => pair (_, t)) (glue_id s.2))).symm
      μIso_hom_natural_right X' f := ConcreteCategory.hom_ext _ _ fun s =>
        ((glue_pair (𝟙 X') f s).trans (congrArg (fun t => pair (t, _)) (glue_id s.1))).symm
      associativity X Y Z := ConcreteCategory.hom_ext _ _ fun s => glue_isoMk _ _ _ _
        (by rintro ((_ | _) | _) <;> rfl)
      left_unitality X := ConcreteCategory.hom_ext _ _ fun s => (glue_isoMk _ _ _ _
        (by rintro (i | i); exacts [PEmpty.elim i, rfl])).symm
      right_unitality X := ConcreteCategory.hom_ext _ _ fun s => (glue_isoMk _ _ _ _
        (by rintro (i | i); exacts [rfl, PEmpty.elim i])).symm }
  braided X Y := ConcreteCategory.hom_ext _ _ fun s => glue_isoMk _ _ _ _
    (by rintro (_ | _) <;> rfl)

/-- The functor of this algebra sends a union of disks to the partial functions on it, and an
inclusion extends them. -/
theorem exists_equiv_partialMap (n : ℕ) (M N : Type u) [TopologicalSpace M] :
    ∃ e : ∀ U : DiskOpens.diskUnions n M,
        (diagram (partialMaps n M N)).obj U ≃ PartialMap N U.1,
      ∀ {U U' : DiskOpens.diskUnions n M} (h : U ⟶ U') s,
        (e U' ((diagram (partialMaps n M N)).map h s)).1 = (e U s).1 := by
  have hc {U : DiskOpens.diskUnions n M} {c d : ((components n M).obj U).index} {x : M}
      (hx : x ∈ ((components n M).obj U).disk c) (hx' : x ∈ ((components n M).obj U).disk d) :
      c = d := by
    by_contra h
    exact Set.disjoint_left.1 (Opens.coe_disjoint.2 (pairwise_disjoint U h)) hx hx'
  refine ⟨fun U =>
    { toFun s := ⟨{p | ∃ c, p ∈ (s c).1}, fun p ⟨c, h⟩ =>
          (iSup_disk U).le (Opens.mem_iSup.2 ⟨c, (s c).2.1 p h⟩), by
        rintro p ⟨c, h⟩ q ⟨d, h'⟩ hpq
        obtain rfl := hc ((s c).2.1 p h) (hpq ▸ (s d).2.1 q h')
        exact (s c).2.2 p h q h' hpq⟩
      invFun t c := ⟨{p | p ∈ t.1 ∧ p.1 ∈ ((components n M).obj U).disk c}, fun p h => h.2,
        fun p h q h' => t.2.2 p h.1 q h'.1⟩
      left_inv s := by
        refine funext fun c => Subtype.ext (Set.ext fun p => ⟨?_, fun h => ⟨⟨c, h⟩, (s c).2.1 p h⟩⟩)
        rintro ⟨⟨d, h⟩, h'⟩
        exact hc ((s d).2.1 p h) h' ▸ h
      right_inv t := Subtype.ext (Set.ext fun p => ⟨fun ⟨c, h⟩ => h.1, fun h =>
        (Opens.mem_iSup.1 ((iSup_disk U).ge (t.2.1 p h))).imp fun c hc => ⟨h, hc⟩⟩) },
    fun h s => Set.ext fun p => ⟨fun ⟨_, c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨_, c, rfl, h⟩⟩⟩

end PartialFunctions

end

end Published2.OpenDisks.Test
