/-
Tests for the direct limit of the Floer groups.
-/
import Canon.StatementNotions.FloerLimit
import Canon.StatementNotions.StepMap.Sanity
import Mathlib.Algebra.Colimit.Module

/-!
# Tests for the direct limit of the Floer groups

* The construction: the maps of a direct system of modules give Mathlib's direct limit; the integers
  with the identity stay as they are, and with the map `-1` they become `ℤ / 2`.
* The universal property: linear maps out of the limit are the families of linear maps on the Floer
  groups that respect the maps of moves.
* Value: on the three-sphere the generator of the diagram of genus zero and that of its
  stabilisation of genus one are one element of the limit, at each level.
* If composites of moves depend on their ends alone, every Floer group maps isomorphically to the
  limit, elements of two groups are the same exactly when the moves carry the one to the other, and
  the limit is the module of the compatible families.
-/

namespace StatementNotions.FloerLimit

open FloerTheory FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer

open scoped DirectSum Manifold ContDiff Polynomial

section Relations

open scoped Classical

variable {R ι : Type*} [Ring R] {A : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  {r : ∀ i j, (A i →ₗ[R] A j) → Prop} {P : Type*} [AddCommGroup P] [Module R P]

/-- A linear map of the direct sum respects the relations when it takes every element and its image
under a map of the family to the same value. -/
theorem relations_le_ker_iff (F : (⨁ i, A i) →ₗ[R] P) :
    relations r ≤ LinearMap.ker F ↔
      ∀ i j m, r i j m → F ∘ₗ DirectSum.lof R ι A j ∘ₗ m = F ∘ₗ DirectSum.lof R ι A i := by
  refine Submodule.span_le.trans ⟨fun h i j m hm => LinearMap.ext fun x => ?_, ?_⟩
  · exact sub_eq_zero.1 ((map_sub F _ _).symm.trans (h ⟨i, j, m, x, hm, rfl⟩))
  · rintro h _ ⟨i, j, m, x, hm, rfl⟩
    exact (map_sub F _ _).trans (sub_eq_zero.2 (LinearMap.congr_fun (h i j m hm) x))

/-- Every element and its image under a map of the family have the same class. -/
theorem mk_of_apply {i j : ι} {m : A i →ₗ[R] A j} (h : r i j m) (x : A i) :
    (Submodule.Quotient.mk (DirectSum.of A j (m x)) : (⨁ i, A i) ⧸ relations r) =
      Submodule.Quotient.mk (DirectSum.of A i x) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨i, j, m, x, h, rfl⟩)

/-- **The construction gives the direct limit of a direct system.** -/
theorem exists_equiv_directLimit [Preorder ι] (f : ∀ i j, i ≤ j → A i →ₗ[R] A j) :
    ∃ e : ((⨁ i, A i) ⧸ relations fun i j m => ∃ h, m = f i j h) ≃ₗ[R] Module.DirectLimit A f,
      ∀ i x, e (Submodule.Quotient.mk (DirectSum.of A i x)) =
        Module.DirectLimit.of R ι A f i x := by
  let F : (⨁ i, A i) →ₗ[R] Module.DirectLimit A f :=
    DirectSum.toModule R ι _ (Module.DirectLimit.of R ι A f)
  have hF : ∀ i x, F (DirectSum.of A i x) = Module.DirectLimit.of R ι A f i x := fun i x =>
    DirectSum.toModule_lof R i x
  let a := Submodule.liftQ (relations fun i j m => ∃ h, m = f i j h) F <|
    (relations_le_ker_iff F).2 fun i j m ⟨h, hm⟩ => LinearMap.ext fun x => by
      subst hm
      exact (hF _ _).trans (Module.DirectLimit.of_f.trans (hF _ _).symm)
  let b := Module.DirectLimit.lift R ι A f
    (fun i => (relations fun i j m => ∃ h, m = f i j h).mkQ ∘ₗ DirectSum.lof R ι A i)
    fun i j h x => mk_of_apply ⟨h, rfl⟩ x
  have hb : ∀ i x, b (Module.DirectLimit.of R ι A f i x) =
      Submodule.Quotient.mk (DirectSum.of A i x) := fun i x => Module.DirectLimit.lift_of ..
  refine ⟨.ofLinearMap a b (Module.DirectLimit.hom_ext fun i => LinearMap.ext fun x => ?_)
    (Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_)),
    hF⟩
  · exact (congrArg a (hb i x)).trans (hF i x)
  · exact (congrArg b (hF i x)).trans (hb i x)

/-- Values: the integers with the identity stay as they are, and with the map `-1` they become
`ℤ / 2`. -/
theorem relations_int :
    relations (fun _ _ m => m = LinearMap.id : Unit → Unit → (ℤ →ₗ[ℤ] ℤ) → Prop) = ⊥ ∧
      Nonempty (((⨁ _ : Unit, ℤ) ⧸
        relations (fun _ _ m => m = -LinearMap.id : Unit → Unit → (ℤ →ₗ[ℤ] ℤ) → Prop))
          ≃ₗ[ℤ] ZMod 2) := by
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  have hof : ∀ z : ⨁ _ : Unit, ℤ, ∃ k : ℤ, z = DirectSum.lof ℤ Unit (fun _ => ℤ) () k := fun z => by
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, (map_zero _).symm⟩
    | of _ k => exact ⟨k, rfl⟩
    | add a b ha hb =>
      obtain ⟨k, rfl⟩ := ha
      obtain ⟨l, rfl⟩ := hb
      exact ⟨k + l, (map_add _ _ _).symm⟩
  refine ⟨Submodule.span_eq_bot.2 ?_, ?_⟩
  · rintro _ ⟨i, j, m, x, rfl, rfl⟩
    exact sub_self _
  let F : (⨁ _ : Unit, ℤ) →ₗ[ℤ] ZMod 2 :=
    DirectSum.toModule ℤ Unit _ fun _ => (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hF : ∀ k : ℤ, F (DirectSum.lof ℤ Unit (fun _ => ℤ) () k) = k :=
    fun k => DirectSum.toModule_lof (M := fun _ : Unit => ℤ)
      (φ := fun _ => (Int.castAddHom (ZMod 2)).toIntLinearMap) ℤ () k
  have hk : relations (fun _ _ m => m = -LinearMap.id : Unit → Unit → (ℤ →ₗ[ℤ] ℤ) → Prop) =
      LinearMap.ker F := by
    refine le_antisymm ((relations_le_ker_iff F).2 fun i j m hm => LinearMap.ext fun x => ?_)
      fun z hz => ?_
    · subst hm
      refine (hF (-x)).trans (Eq.trans ?_ (hF x).symm)
      push_cast
      exact ZMod.neg_eq_self_mod_two _
    · obtain ⟨k, rfl⟩ := hof z
      obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((hF k).symm.trans hz)
      exact Submodule.subset_span ⟨(), (), _, -l, rfl,
        (congrArg (DirectSum.of (fun _ : Unit => ℤ) ())
          (show (2 : ℤ) * l = -(-l) - -l by ring)).trans (map_sub _ _ _)⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans
    (F.quotKerEquivOfSurjective fun a => ⟨_, (hF a.cast).trans (ZMod.intCast_zmod_cast a)⟩)⟩

end Relations

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- An element of a Floer group and its image under the map of a move are the same. -/
theorem of_apply {n n' : FloerVertex X f s} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (h : IsStepMap n n' m) (x : n.floerGroup) : FloerLimit.of n' (m x) = FloerLimit.of n x :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨n, n', m, x, h, rfl⟩)

/-- **The universal property of the direct limit.**  Linear maps on the Floer groups that respect
the maps of moves are the restrictions of exactly one linear map. -/
theorem existsUnique_lift {P : Type*} [AddCommGroup P] [Module (ZMod 2)[X] P]
    (g : ∀ n : FloerVertex X f s, n.floerGroup →ₗ[(ZMod 2)[X]] P)
    (hg : ∀ n n' m, IsStepMap n n' m → g n' ∘ₗ m = g n) :
    ∃! F : FloerLimit X f s →ₗ[(ZMod 2)[X]] P, ∀ n, F ∘ₗ FloerLimit.of n = g n := by
  classical
  let G : (⨁ n : FloerVertex X f s, n.floerGroup) →ₗ[(ZMod 2)[X]] P := DirectSum.toModule _ _ _ g
  have hG : ∀ n, G ∘ₗ DirectSum.lof (ZMod 2)[X] _ (fun n : FloerVertex X f s => n.floerGroup) n =
      g n := fun n => LinearMap.ext fun x => DirectSum.toModule_lof _ _ _
  refine ⟨Submodule.liftQ _ G ((relations_le_ker_iff G).2 fun n n' m h => ?_), hG, fun F hF => ?_⟩
  · rw [← LinearMap.comp_assoc, hG, hG, hg n n' m h]
  · exact Submodule.linearMap_qext _ (DirectSum.linearMap_ext _ fun n => (hF n).trans (hG n).symm)

/-- The direct limit is generated by the images of the Floer groups. -/
theorem iSup_range_of : ⨆ n : FloerVertex X f s, LinearMap.range (FloerLimit.of n) = ⊤ := by
  have h := (existsUnique_lift (X := X) (f := f) (s := s)
    (P := FloerLimit X f s ⧸ ⨆ n : FloerVertex X f s, LinearMap.range (FloerLimit.of n))
    (fun _ => 0) fun _ _ _ _ => LinearMap.zero_comp _).unique (y₁ := Submodule.mkQ _) (y₂ := 0)
    (fun n => LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_iSup_of_mem n ⟨x, rfl⟩)) fun _ => LinearMap.zero_comp _
  exact (Submodule.ker_mkQ _).symm.trans (h ▸ LinearMap.ker_zero)

open StabilisationExample (base basePath baseSphere stabilisedBase) in
/-- Value: on the three-sphere the diagram of genus zero and its stabilisation have the same classes
in the limit, those of the one generator at each level. -/
theorem of_sphere (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ e : (sphereVertex f s).floerGroup ≃ₗ[(ZMod 2)[X]]
        (StabilisedVertexValues.vertex f s).floerGroup,
      (∀ v, FloerLimit.of (StabilisedVertexValues.vertex f s) (e v) =
        FloerLimit.of (sphereVertex f s) v) ∧
      ∀ (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) (j : f.levels),
        e (singleClass (fun a b => levelCount_base basePath a.1 b.1) x j) =
          singleClass (fun a b => levelCount_stabilisedBase StabilisedVertex.path a.1 b.1) y j :=
  let ⟨e, he, _, hv⟩ := exists_isStepMap_stabilisation f s
  ⟨e, of_apply he, hv⟩

section Transitive

variable {Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  (hΦ : IsTransitiveSystem Φ) (h : ∀ n n' m, IsStepMap n n' m → m = (Φ n n').toLinearMap)
  (hc : ∀ n n' : FloerVertex X f s,
    Relation.ReflTransGen (fun a b => IsStepMap a b (Φ a b).toLinearMap) n n')

include hΦ hc

/-- If all vertices are joined by moves of a transitive system, its isomorphisms match the classes
in the limit. -/
theorem of_transitive (n n' : FloerVertex X f s) (x : n.floerGroup) :
    FloerLimit.of n' (Φ n n' x) = FloerLimit.of n x := by
  induction hc n n' with
  | refl => rw [hΦ.1, LinearEquiv.refl_apply]
  | tail _ hs ih => rw [← ih, ← hΦ.2 _ _ _, LinearEquiv.trans_apply]; exact of_apply hs _

include h

/-- **If composites of moves depend on their ends alone, every Floer group maps isomorphically to
the direct limit.** -/
theorem bijective_of (n : FloerVertex X f s) : Function.Bijective (FloerLimit.of n) := by
  obtain ⟨F, hF, -⟩ := existsUnique_lift (fun k => (Φ k n).toLinearMap) fun k k' m hm => by
    rw [h k k' m hm, ← hΦ.2 k k' n]
    rfl
  refine ⟨Function.LeftInverse.injective (g := F) fun x => ?_, LinearMap.range_eq_top.1 ?_⟩
  · exact (LinearMap.congr_fun (hF n) x).trans (by rw [hΦ.1]; rfl)
  · refine top_le_iff.1 (iSup_range_of.ge.trans (iSup_le fun k => ?_))
    rintro _ ⟨x, rfl⟩
    exact ⟨_, of_transitive hΦ hc k n x⟩

/-- Then elements of two Floer groups are the same in the limit exactly when the isomorphism of the
system carries the one to the other. -/
theorem of_eq_of_iff (n n' : FloerVertex X f s) (x : n.floerGroup) (x' : n'.floerGroup) :
    FloerLimit.of n x = FloerLimit.of n' x' ↔ Φ n n' x = x' := by
  rw [← of_transitive hΦ hc n n' x]
  exact (bijective_of hΦ h hc n').1.eq_iff

/-- Then the direct limit is the module of the compatible families, the inverse limit. -/
theorem exists_equiv_compatibleFamilies :
    ∃ e : compatibleFamilies Φ ≃ₗ[(ZMod 2)[X]] FloerLimit X f s,
      ∀ g n, e g = FloerLimit.of n (g.1 n) := by
  rcases isEmpty_or_nonempty (FloerVertex X f s) with hn | ⟨⟨n⟩⟩
  · have : Subsingleton (FloerLimit X f s) :=
      Submodule.subsingleton_iff _ |>.1 (subsingleton_of_bot_eq_top (by
        rw [← iSup_range_of, iSup_of_empty]))
    exact ⟨0, fun g n => hn.elim n⟩
  · refine ⟨.ofBijective (FloerLimit.of n ∘ₗ LinearMap.proj n ∘ₗ (compatibleFamilies Φ).subtype)
      ((bijective_of hΦ h hc n).comp (SystemSanity.bijective_projection hΦ n)), fun g k => ?_⟩
    rw [← g.2 n k]
    exact (of_transitive hΦ hc n k _).symm

end Transitive

end StatementNotions.FloerLimit
