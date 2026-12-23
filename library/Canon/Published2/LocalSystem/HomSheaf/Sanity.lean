import Canon.Lemmas.Links2.LocalSystem.EtaleCovering
import Canon.Published2.LocalSystem.HomSheaf
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tests for the sheaf of morphisms to a local system
-/

namespace Published2.LocalSystem.HomSheafTests

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace Opposite TopCat TopCat.Presheaf Function
open Published2.LocalSystem.Cover

variable {J : Type w} [Category* J] {X : TopCat.{v}} {C : Type u} [Category.{v} C]
  (U : J ⥤ Opens X) (L : Jᵒᵖ ⥤ C) [∀ x : X, IsCofiltered (Around U x)]
  [∀ {i j : Jᵒᵖ} (f : i ⟶ j), IsIso (L.map f)] (c : C)

/-- The section of `Hom(c, L)` over a member of the cover given by a morphism from `c` to the value
of `L` there. -/
def ofHom (j : J) (f : c ⟶ L.obj (op j)) : (homSheaf U L c).presheaf.obj (op (U.obj j)) :=
  ⟨fun x => f ≫ toStalk U L j x x.2,
    PrelocalPredicate.sheafifyOf ⟨j, f, le_rfl, fun _ => rfl⟩⟩

/-- The value at `x` of the germ of a section of `Hom(c, L)`. -/
abbrev homValue (x : X) : (homSheaf U L c).presheaf.stalk x → (c ⟶ stalk U L x) :=
  stalkToFiber _ x

theorem homValue_ofHom (j : J) (f : c ⟶ L.obj (op j)) (x : X) (hx : x ∈ U.obj j) :
    homValue U L c x ((homSheaf U L c).presheaf.germ _ x hx (ofHom U L c j f)) =
      f ≫ toStalk U L j x hx :=
  stalkToFiber_germ _ _ _ _ _

/-- The stalk of the sheaf `Hom(c, L)` at `x` is the set of morphisms from `c` to the stalk of `L`
at `x`. -/
theorem homValue_bijective (x : X) : Bijective (homValue U L c x) := by
  refine ⟨stalkToFiber_injective _ x fun V W s hs t ht h => ?_, fun f => ?_⟩
  · obtain ⟨V', hV', a, i, f, hi, hf⟩ := hs ⟨x, V.2⟩
    obtain ⟨W', hW', b, j, g, hj, hg⟩ := ht ⟨x, W.2⟩
    let k := IsCofiltered.min (⟨i, hi hV'⟩ : Around U x) ⟨j, hj hW'⟩
    have p : k.1 ⟶ i := (IsCofiltered.minToLeft (⟨i, hi hV'⟩ : Around U x) ⟨j, hj hW'⟩).hom
    have q : k.1 ⟶ j := (IsCofiltered.minToRight (⟨i, hi hV'⟩ : Around U x) ⟨j, hj hW'⟩).hom
    have key : f ≫ L.map p.op = g ≫ L.map q.op := by
      rw [← cancel_mono (toStalk U L k.1 x k.2), Category.assoc, Category.assoc, map_toStalk,
        map_toStalk]
      exact (hf ⟨x, hV'⟩).symm.trans (h.trans (hg ⟨x, hW'⟩))
    refine ⟨⟨V' ⊓ W' ⊓ U.obj k.1, ⟨hV', hW'⟩, k.2⟩,
      homOfLE (inf_le_left.trans (inf_le_left.trans a.le)),
      homOfLE (inf_le_left.trans (inf_le_right.trans b.le)), ?_⟩
    rintro ⟨y, ⟨hyV, hyW⟩, hyk⟩
    refine (hf ⟨y, hyV⟩).trans (Eq.trans ?_ (hg ⟨y, hyW⟩).symm)
    rw [← map_toStalk U L p y hyk, ← map_toStalk U L q y hyk, ← Category.assoc, key,
      Category.assoc]
  · obtain ⟨j, hj⟩ := (IsCofiltered.nonempty (C := Around U x)).some
    exact ⟨_, (homValue_ofHom U L c j (f ≫ inv (toStalk U L j x hj)) x hj).trans (by simp)⟩

/-- On a connected space, if the whole space is a member of the cover, a section of `Hom(c, L)` over
the whole space is given by one morphism from `c` to the value of `L` there. -/
theorem exists_eq_comp_toStalk [ConnectedSpace X] {j : J} (hj : ⊤ ≤ U.obj j)
    (s : (homSheaf U L c).presheaf.obj (op ⊤)) :
    ∃ f : c ⟶ L.obj (op j), ∀ x : (⊤ : Opens X), s.1 x = f ≫ toStalk U L j x (hj x.2) := by
  have h : IsLocallyConstant fun x : (⊤ : Opens X) => s.1 x ≫ inv (toStalk U L j x (hj x.2)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨V, hV, a, i, f, hi, hf⟩ := s.2 x
    let k := IsCofiltered.min (⟨i, hi hV⟩ : Around U x.1) ⟨j, hj x.2⟩
    have p : k.1 ⟶ i := (IsCofiltered.minToLeft (⟨i, hi hV⟩ : Around U x.1) ⟨j, hj x.2⟩).hom
    have q : k.1 ⟶ j := (IsCofiltered.minToRight (⟨i, hi hV⟩ : Around U x.1) ⟨j, hj x.2⟩).hom
    have key (y : (⊤ : Opens X)) (hyV : y.1 ∈ V) (hyk : y.1 ∈ U.obj k.1) :
        s.1 y ≫ inv (toStalk U L j y (hj y.2)) = f ≫ L.map p.op ≫ inv (L.map q.op) := by
      rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, ← map_toStalk U L q y hyk,
        IsIso.inv_hom_id_assoc, map_toStalk]
      exact hf ⟨y, hyV⟩
    filter_upwards [((V ⊓ U.obj k.1).isOpen.preimage continuous_subtype_val).mem_nhds ⟨hV, k.2⟩]
      with y hy
    exact (key y hy.1 hy.2).trans (key x hV k.2).symm
  have : PreconnectedSpace (⊤ : Opens X) := Subtype.preconnectedSpace isPreconnected_univ
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact ⟨_, fun y => (IsIso.comp_inv_eq _).1 (h.apply_eq_of_preconnectedSpace y ⟨x, trivial⟩)⟩

/-- The sheaf `Hom(c, L)` is locally constant: its étalé space is a covering space. -/
theorem isCoveringMap_base_homSheaf :
    IsCoveringMap (EtaleSpace.base (F := (homSheaf U L c).presheaf)) := by
  refine isCoveringMap_base_of_sections fun x => ?_
  obtain ⟨j, hj⟩ := (IsCofiltered.nonempty (C := Around U x)).some
  refine ⟨U.obj j, hj, c ⟶ L.obj (op j), ofHom U L c j, fun y hy => ?_⟩
  rw [← (homValue_bijective U L c y).of_comp_iff']
  convert (Iso.homToEquiv (asIso (toStalk U L j y hy)) (Z := c)).bijective using 1
  exact funext fun f => homValue_ofHom U L c j f y hy

/-- On a connected space two sections of `Hom(c, L)` over the whole space that have the same germ at
one point are equal. -/
theorem eq_of_germ_eq [PreconnectedSpace X] (s t : (homSheaf U L c).presheaf.obj (op ⊤)) (x : X)
    (h : (homSheaf U L c).presheaf.germ ⊤ x (Opens.mem_top x) s =
      (homSheaf U L c).presheaf.germ ⊤ x (Opens.mem_top x) t) : s = t := by
  have : PreconnectedSpace (⊤ : Opens X) := Subtype.preconnectedSpace isPreconnected_univ
  have e := (isCoveringMap_base_homSheaf U L c).eq_of_comp_eq (etaleSection s).continuous
    (etaleSection t).continuous rfl ⟨x, Opens.mem_top x⟩ (congrArg (EtaleSpace.mk x) h)
  refine TopCat.Presheaf.section_ext (homSheaf U L c) _ _ _ fun y hy => ?_
  simpa [etaleSection] using congrFun e ⟨y, hy⟩

end

end Published2.LocalSystem.HomSheafTests
