import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Manifold.SingularHomology
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Gluing first cohomology classes

Homomorphisms on the first homology of two open sets covering a space which agree on their
intersection extend, into a divisible group, to one on the first homology of the space. They
determine it when no class of points of the intersection dies in both open sets.
-/

noncomputable section

namespace Canon

variable {X : Type} [TopologicalSpace X] {U V : Set X} {A : Type} [AddCommGroup A]

/-- Cycles of the two open sets whose sum bounds come, up to boundaries, from one cycle of the
intersection. -/
theorem exists_intersection_cycle (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    {a : singularChains U 1} {b : singularChains V 1} (ha : a ∈ singularCycles U 0)
    {c : singularChains X 2}
    (hc : singularBoundary X 1 c =
      pushChain (subtypeInclusion U) 1 a + pushChain (subtypeInclusion V) 1 b) :
    ∃ t ∈ singularCycles ↥(U ∩ V) 0, ∃ (p : singularChains U 2) (q : singularChains V 2),
      a - pushChain (ContinuousMap.inclusion Set.inter_subset_left) 1 t = singularBoundary U 1 p ∧
        b + pushChain (ContinuousMap.inclusion Set.inter_subset_right) 1 t =
          singularBoundary V 1 q := by
  obtain ⟨w, hw, hwc⟩ := exists_smallChains_boundary_eq (U := fun i : Bool ↦ cond i U V)
    (bool_isOpen hU hV) (bool_cover hcover)
    (add_mem (chainsWithin_le_smallChains _ true (pushChain_mem _ (fun x ↦ x.2) a))
      (chainsWithin_le_smallChains _ false (pushChain_mem _ (fun x ↦ x.2) b)))
    (c := c) hc
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_smallChains_pair hw
  rw [map_add] at hwc
  obtain ⟨p', rfl⟩ := exists_pushChain_eq hp
  obtain ⟨q', rfl⟩ := exists_pushChain_eq hq
  rw [← pushChain_singularBoundary, ← pushChain_singularBoundary] at hwc
  have hkey : pushChain (subtypeInclusion U) 1 (a - singularBoundary U 1 p') =
      -pushChain (subtypeInclusion V) 1 (b - singularBoundary V 1 q') := by
    rw [map_sub, map_sub, neg_sub, sub_eq_sub_iff_add_eq_add,
      add_comm (pushChain (subtypeInclusion V) 1 (singularBoundary V 1 q'))]
    exact hwc.symm
  obtain ⟨t, ht⟩ := exists_pushChain_eq (mem_chainsWithin_inter
    (pushChain_mem (subtypeInclusion U) (fun x ↦ x.2) (a - singularBoundary U 1 p'))
    (hkey ▸ neg_mem (pushChain_mem (subtypeInclusion V) (fun x ↦ x.2) _)))
  have htU : pushChain (ContinuousMap.inclusion Set.inter_subset_left) 1 t =
      a - singularBoundary U 1 p' :=
    pushChain_subtypeInclusion_injective U ((pushChain_comp _ _ t).symm.trans ht)
  have htV : pushChain (ContinuousMap.inclusion Set.inter_subset_right) 1 t =
      -(b - singularBoundary V 1 q') :=
    pushChain_subtypeInclusion_injective V ((pushChain_comp _ _ t).symm.trans
      ((ht.trans hkey).trans (map_neg _ _).symm))
  refine ⟨t, ?_, p', q', by rw [htU, sub_sub_cancel],
    by rw [htV, ← sub_eq_add_neg, sub_sub_cancel]⟩
  show singularBoundary _ 0 t = 0
  refine pushChain_subtypeInclusion_injective (U ∩ V) ?_
  rw [pushChain_singularBoundary, ht, map_zero, ← pushChain_singularBoundary, map_sub,
    singularBoundary_boundary, show singularBoundary U 0 a = 0 from ha, sub_zero, map_zero]

/-- The image of a cycle is a cycle. -/
theorem pushChain_mem_singularCycles {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    {a : singularChains X 1} (ha : a ∈ singularCycles X 0) :
    pushChain f 1 a ∈ singularCycles Y 0 := by
  show singularBoundary Y 0 _ = 0
  rw [← pushChain_singularBoundary, show singularBoundary X 0 a = 0 from ha, map_zero]

/-- A chain that differs from a pushed cycle by a boundary has the pushed class. -/
theorem cycleClass_eq_map_of_sub_eq {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    {t : singularCycles X 0} {a : singularCycles Y 0} {p : singularChains Y 2}
    (h : a.1 - pushChain f 1 t.1 = singularBoundary Y 1 p) :
    cycleClass Y 0 a = singularHomologyMap 1 f (cycleClass X 0 t) := by
  rw [singularHomologyMap_cycleClass f t (pushChain_mem_singularCycles f t.2), ← sub_eq_zero,
    ← map_sub, cycleClass_eq_zero_iff]
  exact ⟨p, h.symm⟩

/-- Mayer–Vietoris in degree one for homomorphisms: if `u` and `v` agree on the intersection of
two open sets covering `X` they are the restrictions of one homomorphism on `H₁ X`. -/
theorem exists_singularHomology_hom_extension [DivisibleBy A ℤ] (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (u : singularHomology 1 U →+ A) (v : singularHomology 1 V →+ A)
    (h : ∀ x : singularHomology 1 ↥(U ∩ V),
      u (singularHomologyMap 1 (ContinuousMap.inclusion Set.inter_subset_left) x) =
        v (singularHomologyMap 1 (ContinuousMap.inclusion Set.inter_subset_right) x)) :
    ∃ w : singularHomology 1 X →+ A,
      (∀ x, w (singularHomologyMap 1 (subtypeInclusion U) x) = u x) ∧
        ∀ y, w (singularHomologyMap 1 (subtypeInclusion V) y) = v y := by
  let Φ : singularHomology 1 U × singularHomology 1 V →+ singularHomology 1 X :=
    (singularHomologyMap 1 (subtypeInclusion U)).coprod
      (singularHomologyMap 1 (subtypeInclusion V))
  have key : ∀ p, Φ p = 0 → u p.1 + v p.2 = 0 := by
    rintro ⟨x, y⟩ hp
    obtain ⟨⟨a, ha⟩, rfl⟩ := cycleClass_surjective x
    obtain ⟨⟨b, hb⟩, rfl⟩ := cycleClass_surjective y
    have hp0 : cycleClass X 0 (⟨_, pushChain_mem_singularCycles (subtypeInclusion U) ha⟩ +
        ⟨_, pushChain_mem_singularCycles (subtypeInclusion V) hb⟩) = 0 :=
      ((map_add (cycleClass X 0) _ _).trans (congrArg₂ (· + ·)
        (singularHomologyMap_cycleClass (subtypeInclusion U) ⟨a, ha⟩ _).symm
        (singularHomologyMap_cycleClass (subtypeInclusion V) ⟨b, hb⟩ _).symm)).trans hp
    obtain ⟨c, hc⟩ := (cycleClass_eq_zero_iff _).1 hp0
    obtain ⟨t, ht, p, q, hp', hq'⟩ := exists_intersection_cycle hU hV hcover ha hc
    have hx : cycleClass U 0 ⟨a, ha⟩ = singularHomologyMap 1 _ (cycleClass _ 0 ⟨t, ht⟩) :=
      cycleClass_eq_map_of_sub_eq _ hp'
    have hy : cycleClass V 0 ⟨b, hb⟩ = singularHomologyMap 1 _ (cycleClass _ 0 (-⟨t, ht⟩)) :=
      cycleClass_eq_map_of_sub_eq (a := ⟨b, hb⟩) _ (p := q)
        (by rw [AddSubgroup.coe_neg, map_neg, sub_neg_eq_add]; exact hq')
    calc u (cycleClass U 0 ⟨a, ha⟩) + v (cycleClass V 0 ⟨b, hb⟩)
        = u (singularHomologyMap 1 _ (cycleClass _ 0 ⟨t, ht⟩)) +
            v (singularHomologyMap 1 _ (cycleClass _ 0 (-⟨t, ht⟩))) := by rw [hx, hy]
      _ = 0 := by rw [map_neg, map_neg, map_neg, h, add_neg_cancel]
  let ψ : Φ.range →+ A := Φ.rangeRestrict.liftOfSurjective Φ.rangeRestrict_surjective
    ⟨u.coprod v, fun p hp => key p (congrArg Subtype.val hp)⟩
  obtain ⟨w, hw⟩ := (Module.Baer.of_divisible (A := A)).extension_property_addMonoidHom
    Φ.range.subtype Subtype.val_injective ψ
  have hval : ∀ p, w (Φ p) = u p.1 + v p.2 := fun p =>
    (DFunLike.congr_fun hw (Φ.rangeRestrict p)).trans
      (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨u.coprod v, _⟩ p)
  exact ⟨w, fun x => by simpa [Φ] using hval (x, 0), fun y => by simpa [Φ] using hval (0, y)⟩

/-- A homomorphism on `H₁ X` is determined by its restrictions to two open sets covering `X`, if
no class of points of their intersection dies in both. -/
theorem singularHomology_hom_ext (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (h0 : ∀ y : ReducedHomology ↥(U ∩ V) 0,
      reducedMap (ContinuousMap.inclusion Set.inter_subset_left) 0 y = 0 →
        reducedMap (ContinuousMap.inclusion Set.inter_subset_right) 0 y = 0 → y = 0)
    {w w' : singularHomology 1 X →+ A}
    (hu : ∀ x, w (singularHomologyMap 1 (subtypeInclusion U) x) =
      w' (singularHomologyMap 1 (subtypeInclusion U) x))
    (hv : ∀ x, w (singularHomologyMap 1 (subtypeInclusion V) x) =
      w' (singularHomologyMap 1 (subtypeInclusion V) x)) : w = w' := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := (reducedHomologyEquiv X 0).surjective x
  have hd := reducedMap_inclusion_connectingMap hU hV hcover x
  obtain ⟨a, b, rfl⟩ := exists_eq_add_of_connectingMap_eq_zero hU hV hcover (h0 _ hd.1 hd.2)
  simp only [map_add, reducedHomologyEquiv_naturality, hu, hv]

/-- A homomorphism that vanishes on two disjoint open sets vanishes on their union. -/
theorem map_subtypeInclusion_union_eq_zero (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (u : singularHomology 1 X →+ A) (hu : ∀ x, u (singularHomologyMap 1 (subtypeInclusion U) x) = 0)
    (hv : ∀ x, u (singularHomologyMap 1 (subtypeInclusion V) x) = 0)
    (x : singularHomology 1 ↥(U ∪ V)) :
    u (singularHomologyMap 1 (subtypeInclusion (U ∪ V)) x) = 0 := by
  refine DFunLike.congr_fun (singularHomology_hom_ext (w' := 0)
    (w := u.comp (singularHomologyMap 1 (subtypeInclusion (U ∪ V))))
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (Set.eq_univ_of_forall fun p ↦ p.2) (fun y _ _ ↦ ?_) (fun z ↦ ?_) fun z ↦ ?_) x
  · have : IsEmpty ↥((Subtype.val ⁻¹' U : Set ↥(U ∪ V)) ∩ Subtype.val ⁻¹' V) :=
      ⟨fun p ↦ hdisj.le_bot p.2⟩
    obtain ⟨c, rfl⟩ := reducedClass_surjective y
    exact reducedClass_eq_zero.2 ⟨0, (map_zero _).trans (DFunLike.congr_fun
      (singularChains_addHom_ext (f := 0) (g := AddMonoidHom.id _)
        fun σ ↦ isEmptyElim (σ (stdSimplex.vertex 0))) c.1)⟩
  · simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, ← singularHomologyMap_comp]
    refine (congrArg u ?_).trans (hu (singularHomologyMap 1 ⟨fun p ↦ ⟨p.1.1, p.2⟩, by fun_prop⟩ z))
    rw [← singularHomologyMap_comp]
    rfl
  · simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, ← singularHomologyMap_comp]
    refine (congrArg u ?_).trans (hv (singularHomologyMap 1 ⟨fun p ↦ ⟨p.1.1, p.2⟩, by fun_prop⟩ z))
    rw [← singularHomologyMap_comp]
    rfl

end Canon

end
