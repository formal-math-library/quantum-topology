import Canon.Lemmas.Links2.LocalSystem.CoveringSections
import Canon.Lemmas.Links2.LocalSystem.SmallPaths
import Canon.Lemmas.Links2.LocalSystem.Transport
import Canon.Published2.LocalSystem.Cover
import Canon.Published2.LocalSystem.HomSheaf.Sanity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Tests for local systems on directed open covers
-/

namespace Published2.LocalSystem.Cover.Tests

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace Opposite TopCat TopCat.Presheaf Function HomSheafTests

section HomSheaf

variable {J : Type w} [Category* J] {X : TopCat.{v}} {C : Type u} [Category.{v} C]
  (U : J ⥤ Opens X) (L : Jᵒᵖ ⥤ C) [∀ x : X, IsCofiltered (Around U x)]
  [∀ {i j : Jᵒᵖ} (f : i ⟶ j), IsIso (L.map f)] (c : C)

/-- Parallel transport in the sheaf `Hom(c, L)` is composition with parallel transport in `L`. -/
theorem homValue_transport {x y : X} (γ : Path.Homotopic.Quotient x y)
    (g : (homSheaf U L c).presheaf.stalk x) :
    homValue U L c y (LocalSystem.transport (isCoveringMap_base_homSheaf U L c) γ g) =
      homValue U L c x g ≫ transport U L γ := by
  refine pathClass_induction (V := fun j => (U.obj j : Set X)) (fun j => (U.obj j).isOpen)
    (fun x => (IsCofiltered.nonempty (C := Around U x)).elim fun j => ⟨j.1, j.2⟩)
    (P := fun x y γ => ∀ g : (homSheaf U L c).presheaf.stalk x,
      homValue U L c y (LocalSystem.transport (isCoveringMap_base_homSheaf U L c) γ g) =
        homValue U L c x g ≫ transport U L γ) (fun x y z γ δ hγ hδ g => ?_)
    (fun j x y γ hγ g => ?_) γ g
  · rw [LocalSystem.transport_trans, transport_trans, ← Category.assoc, ← hγ, ← hδ]
    rfl
  · have hx : x ∈ U.obj j := by simpa using hγ 0
    have hy : y ∈ U.obj j := by simpa using hγ 1
    obtain ⟨f, hf⟩ : ∃ f, (homSheaf U L c).presheaf.germ _ x hx (ofHom U L c j f) = g :=
      ⟨homValue U L c x g ≫ inv (toStalk U L j x hx), (homValue_bijective U L c x).injective
        ((homValue_ofHom ..).trans (by simp))⟩
    rw [← hf, transport_germ _ _ hx hy γ hγ, homValue_ofHom, homValue_ofHom,
      Category.assoc, toStalk_transport U L hx hy γ hγ]

end HomSheaf

section Representation

variable (X : Type u) [TopologicalSpace X] {C : Type*} [Category* C]

/-- The path connected open sets in which any two paths with the same ends are homotopic in `X`. -/
abbrev Small : Type _ :=
  ObjectProperty.FullSubcategory fun V : Opens X => IsPathConnected (V : Set X) ∧
    ∀ ⦃x y : X⦄ (γ δ : Path x y), (∀ t, γ t ∈ V) → (∀ t, δ t ∈ V) → γ.Homotopic δ

variable {X}

/-- The cover of `X` by the small open sets. -/
abbrev incl : Small X ⥤ Opens X :=
  ObjectProperty.ι _

/-- A point of a small open set. -/
def pt (V : Small X) : X :=
  V.2.1.nonempty.some

theorem pt_mem (V : Small X) : pt V ∈ V.1 :=
  V.2.1.nonempty.some_mem

/-- The class of the paths from `x` to `y` inside a small open set. -/
def short (V : Small X) {x y : X} (hx : x ∈ V.1) (hy : y ∈ V.1) :
    (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :=
  Path.Homotopic.Quotient.mk (V.2.1.joinedIn x hx y hy).somePath

theorem short_eq (V : Small X) {x y : X} (hx : x ∈ V.1) (hy : y ∈ V.1) (γ : Path x y)
    (hγ : ∀ t, γ t ∈ V.1) : short V hx hy = Path.Homotopic.Quotient.mk γ :=
  Path.Homotopic.Quotient.eq.2 (V.2.2 _ _ (V.2.1.joinedIn x hx y hy).somePath_mem hγ)

theorem short_comp {V W : Small X} (h : W.1 ≤ V.1) {x y z : X} (hx : x ∈ V.1) (hy : y ∈ W.1)
    (hz : z ∈ W.1) : short V hx (h hy) ≫ short W hy hz = short V hx (h hz) := by
  refine ((short_eq V hx (h hz) ((V.2.1.joinedIn x hx y (h hy)).somePath.trans
    (W.2.1.joinedIn y hy z hz).somePath) fun t => ?_).trans ?_).symm
  · rw [Path.trans_apply]
    split_ifs
    · exact (V.2.1.joinedIn x hx y (h hy)).somePath_mem _
    · exact h ((W.2.1.joinedIn y hy z hz).somePath_mem _)
  · exact Path.Homotopic.Quotient.mk_trans _ _

/-- The local system on the small open sets given by a functor on the fundamental groupoid. -/
def ofFunctor (T : FundamentalGroupoid X ⥤ C) : (Small X)ᵒᵖ ⥤ C where
  obj V := T.obj ⟨pt V.unop⟩
  map {V W} f := T.map (short V.unop (pt_mem _) (f.unop.hom.le (pt_mem W.unop)))
  map_id V := by
    rw [← T.map_id]
    exact congrArg T.map (short_eq V.unop _ _ (.refl _) fun _ => pt_mem _)
  map_comp {V W Z} f g := by
    rw [← T.map_comp]
    exact congrArg T.map (short_comp f.unop.hom.le _ _ _).symm

/-- Every functor on the fundamental groupoid of `X` is the monodromy functor of a local system on a
directed open cover, if `X` is locally path connected and semilocally simply connected. -/
theorem exists_iso_monodromyFunctor [LocallyPathConnectedSpace X]
    (hX : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ ∀ ⦃y z : X⦄ (γ δ : Path y z),
      (∀ t, γ t ∈ V) → (∀ t, δ t ∈ V) → γ.Homotopic δ) (T : FundamentalGroupoid X ⥤ C) :
    ∃ (J : Type u) (_ : Category.{u} J) (U : J ⥤ Opens X) (L : Jᵒᵖ ⥤ C)
      (_ : ∀ x, IsCofiltered (Around U x)) (_ : ∀ {i j : Jᵒᵖ} (f : i ⟶ j), IsIso (L.map f)),
      Nonempty (monodromyFunctor U L ≅ T) := by
  have small (x : X) (V : Opens X) (hx : x ∈ V) : ∃ W : Small X, x ∈ W.1 ∧ W.1 ≤ V := by
    obtain ⟨V', hxV', hV'⟩ := hX x
    have h : x ∈ (V ⊓ V' : Opens X) := ⟨hx, hxV'⟩
    exact ⟨⟨⟨pathComponentIn (V ⊓ V' : Opens X) x, (V ⊓ V').isOpen.pathComponentIn x⟩,
      isPathConnected_pathComponentIn h, fun y z γ δ hγ hδ => hV' γ δ
        (fun t => (pathComponentIn_subset (hγ t)).2) fun t => (pathComponentIn_subset (hδ t)).2⟩,
      mem_pathComponentIn_self h, fun y hy => (pathComponentIn_subset hy).1⟩
  have hU (x : X) : IsCofiltered (Around incl x) :=
    { cone_objs := fun V W => by
        obtain ⟨Z, hxZ, hZ⟩ := small x (V.1.1 ⊓ W.1.1) ⟨V.2, W.2⟩
        exact ⟨⟨Z, hxZ⟩, ⟨⟨homOfLE (hZ.trans inf_le_left)⟩⟩, ⟨⟨homOfLE (hZ.trans inf_le_right)⟩⟩,
          trivial⟩
      cone_maps := fun V W f g => ⟨V, 𝟙 V, by ext; exact Subsingleton.elim _ _⟩
      nonempty := (small x ⊤ trivial).elim fun V h => ⟨⟨V, h.1⟩⟩ }
  have hL {V W : (Small X)ᵒᵖ} (f : V ⟶ W) : IsIso ((ofFunctor T).map f) :=
    inferInstanceAs (IsIso (T.map _))
  refine ⟨Small X, inferInstance, incl, ofFunctor T, hU, hL, ?_⟩
  let e (x : X) : stalk incl (ofFunctor T) x ⟶ T.obj ⟨x⟩ :=
    Limits.colimit.desc (around incl (ofFunctor T) x)
      { pt := T.obj ⟨x⟩
        ι :=
          { app := fun V => T.map (short V.unop.1 (pt_mem _) V.unop.2)
            naturality := fun V W f => by
              refine (T.map_comp _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
              exact congrArg T.map (short_comp f.unop.hom.hom.le _ _ _) } }
  have he (V : Small X) (x : X) (hx : x ∈ V.1) : toStalk incl (ofFunctor T) V x hx ≫ e x =
      T.map (short V (pt_mem V) hx) := Limits.colimit.ι_desc _ _
  have he' (x : X) : IsIso (e x) := by
    obtain ⟨V, hV, -⟩ := small x ⊤ trivial
    have : IsIso (toStalk incl (ofFunctor T) V x hV ≫ e x) :=
      (he V x hV).symm ▸ Functor.map_isIso T _
    exact IsIso.of_isIso_comp_left (toStalk incl (ofFunctor T) V x hV) (e x)
  refine ⟨NatIso.ofComponents (fun x => (asIso (e x.as) :)) fun {x y} γ => ?_⟩
  refine pathClass_induction (V := fun V : Small X => (V.1 : Set X)) (fun V => V.1.isOpen)
    (fun x => (small x ⊤ trivial).elim fun V h => ⟨V, h.1⟩)
    (P := fun x y γ => transport incl (ofFunctor T) γ ≫ e y = e x ≫ T.map (X := ⟨x⟩) (Y := ⟨y⟩) γ)
    (fun x y z γ δ hγ hδ => ?_) (fun V x y γ hγ => ?_) γ
  · rw [transport_trans, Category.assoc, hδ, ← Category.assoc, hγ, Category.assoc, ← T.map_comp]
    rfl
  · have hx : x ∈ V.1 := by simpa using hγ 0
    have hy : y ∈ V.1 := by simpa using hγ 1
    rw [← cancel_epi (toStalk incl (ofFunctor T) V x hx), ← Category.assoc,
      toStalk_transport _ _ hx hy γ hγ, he, ← Category.assoc, he]
    exact (congrArg T.map ((short_comp le_rfl (pt_mem V) hx hy).symm.trans
      (congrArg _ (short_eq V hx hy γ hγ)))).trans (T.map_comp _ _)

end Representation

section Circle

/-- On the circle there is a local system of sets whose parallel transport once round the circle is
not the identity. -/
theorem exists_transport_loop_ne :
    ∃ (J : Type) (_ : Category.{0} J) (U : J ⥤ Opens (AddCircle (1 : ℝ))) (L : Jᵒᵖ ⥤ Type)
      (_ : ∀ x, IsCofiltered (Around U x)) (_ : ∀ {i j : Jᵒᵖ} (f : i ⟶ j), IsIso (L.map f)),
      transport U L (.mk loop) ≠ 𝟙 (stalk U L 0) := by
  have hp := AddCircle.isCoveringMap_coe (1 : ℝ)
  have := (hp.isLocalHomeomorph.isOpenMap.isQuotientMap hp.continuous
    QuotientAddGroup.mk_surjective).locallyPathConnectedSpace
  obtain ⟨J, _, U, L, _, _, ⟨e⟩⟩ := exists_iso_monodromyFunctor (exists_isOpen_homotopic
    hp.isLocalHomeomorph QuotientAddGroup.mk_surjective) hp.monodromyFunctor
  refine ⟨J, inferInstance, U, L, inferInstance, inferInstance, fun h => ?_⟩
  have h₁ := e.hom.naturality (X := ⟨0⟩) (Y := ⟨0⟩) (.mk loop)
  have h₂ : hp.monodromyFunctor.map (X := ⟨0⟩) (Y := ⟨0⟩) (.mk loop) = 𝟙 _ := by
    rw [← cancel_epi (e.hom.app ⟨0⟩), ← h₁, Category.comp_id]
    exact (congrArg (· ≫ _) h).trans (Category.id_comp _)
  have h₃ : (0 : ℝ) + 1 = 0 :=
    (monodromy_loop 0 (QuotientAddGroup.mk_zero _)).symm.trans
      (congrArg (fun f => (f.hom ⟨0, QuotientAddGroup.mk_zero _⟩).1) h₂)
  simp at h₃

end Circle

end

end Published2.LocalSystem.Cover.Tests
