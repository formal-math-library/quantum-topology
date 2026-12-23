/-
The twist and the half twist of the standard spheres in Turaev's construction.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.MarkRays
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Sphere
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Weight
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereHom
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.ModelTurns

/-!
# The moves of the standard spheres in Turaev's construction

The space of a standard sphere is read as the morphisms from the unit into the word of the
colours of its points, from the last to the first.  In these readings the twist at a point after
the first acts as the twist of its letter, and the half twist of two such neighbours as their
braiding.

## Main results

* `FarTopology.ConformalBlocks.Skein.DiscFamily.exists_morphism_of_homotopy`: a homotopy of the
  model which moves the discs rigidly as a morphism of the extended surface.
* `FarTopology.ConformalBlocks.Skein.DiscFamily.map_cylinder_readVec`: a cylinder of it on the
  vectors.
* `FarTopology.ConformalBlocks.Skein.exists_readings`: readings by the balls at the words, for
  given data of the functor.
* `FarTopology.ConformalBlocks.Skein.FollowsMotions.map_pointTurnHom`,
  `FarTopology.ConformalBlocks.Skein.FollowsMotions.map_halfTurn`: the two moves on such readings.
* `FarTopology.ConformalBlocks.Skein.exists_readouts`: the readings and the two moves.

## Main definitions

* `FarTopology.ConformalBlocks.Skein.FollowsMotions`: readings on which a morphism given by a
  motion of the model acts as the motion does on the balls at the words.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR Set Function
open BordismPresentation.ModularFunctor
open DefectTQFT.MappingCylinder
open TensorCat (tensorWord braidAt twistAt)
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.Skein

open ParametrizedSurface (StandardSphere Morphism IsDiscHomeo DiscHomeo)

namespace DiscFamily

variable {S : MarkedSurface} {n : ℕ} (D : DiscFamily S)

/-- **A homotopy which moves the discs rigidly**: its start and its end are in one class. -/
theorem exists_morphism_of_homotopy (P : StandardSphere D.parametrized n)
    (d : MarkedSurface.Morphism.MarkedDiffeo S S) (τ : _root_.Equiv.Perm (Fin n))
    (H : C(I × S.surface.carrier, S.surface.carrier)) (hbij : ∀ t, Bijective fun x => H (t, x))
    (h1 : ∀ x, H (1, x) = d.1 x)
    (hdisc : ∀ t (a : Fin n) (w : ℂ), ‖w‖ ≤ 1 / 2 →
      H (t, P.model ((2 * (a : ℕ) + w : ℂ) : OnePoint ℂ)) =
        P.model ((2 * (τ a : ℕ) + w : ℂ) : OnePoint ℂ)) :
    ∃ (f : Morphism D.parametrized D.parametrized) (g : S.surface.carrier ≃ₜ S.surface.carrier)
      (h : DiscHomeo f.perm),
      f.IsRepresentedBy g ∧ f.weight = 0 ∧ (∀ x, g x = H (0, x)) ∧
        (∀ k, f.perm (P.order k) = P.order (τ k)) ∧
        Quot.mk _ h = f.isotopyClass ∧ D.model.Represents D.model h d.1 ∧
        ∀ x : S.points, @Subtype.val _ (· ∈ S.points) (f.perm x) = d.1 x := by
  let k : I → S.surface.carrier ≃ₜ S.surface.carrier := fun t =>
    Continuous.homeoOfEquivCompactToT2 (f := _root_.Equiv.ofBijective _ (hbij t))
      (H.continuous.comp (continuous_const.prodMk continuous_id))
  have hk : ∀ t x, k t x = H (t, x) := fun t x => rfl
  let π : _root_.Equiv.Perm S.points := (P.order.symm.trans τ).trans P.order
  have hπ : ∀ a, π (P.order a) = P.order (τ a) := fun a => by
    show P.order (τ (P.order.symm (P.order a))) = _
    rw [_root_.Equiv.symm_apply_apply]
  have hd : ∀ t, IsDiscHomeo (S := D.parametrized) (T := D.parametrized) π (k t) := fun t => by
    let ρ : C(I, I) := ⟨fun s => ⟨1 - (s : ℝ) * (1 - (t : ℝ)),
      by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2], by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩,
      by fun_prop⟩
    refine ⟨homeomorphPreserves_of_path (b := d.1.toHomeomorph)
      ((preserves_iff_homeomorphPreserves d.1).1 d.2.1)
      (H.comp ((ρ.comp ContinuousMap.fst).prodMk ContinuousMap.snd))
      (fun s => hbij (ρ s)) (fun x => ?_) (fun x => ?_), fun i z hz => ?_⟩
    · show H (ρ 0, x) = d.1 x
      rw [← h1, show ρ 0 = 1 from Subtype.ext (by simp [ρ])]
    · show H (ρ 1, x) = k t x
      rw [hk, show ρ 1 = t from Subtype.ext (by simp [ρ])]
    · obtain ⟨a, rfl⟩ := P.order.surjective i
      refine (congrArg (k t) (P.disc_eq a z hz)).trans ((hk t _).trans
        ((hdisc t a (z / 2) ?_).trans ((P.disc_eq (τ a) z hz).symm.trans
          (congrArg (D.parametrized.disc · z) (hπ a).symm))))
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      simp
      linarith
  have he : k 1 = d.1.toHomeomorph := Homeomorph.ext fun x => (hk 1 x).trans (h1 x)
  have hd1 : IsDiscHomeo (S := D.parametrized) (T := D.parametrized) π d.1.toHomeomorph :=
    he ▸ hd 1
  refine ⟨⟨π, Quot.mk _ ⟨k 0, hd 0⟩, 0⟩, k 0, ⟨_, hd1⟩, ⟨hd 0, rfl⟩, rfl, hk 0, hπ,
    (Quot.sound ⟨H, fun x => (hk 0 x).symm, fun x => h1 x,
      fun t => ⟨⟨k t, hd t⟩, fun x => rfl⟩⟩).symm,
    ⟨⟨fun p => d.1 p.2, d.1.continuous.comp continuous_snd⟩, fun _ => d.1.bijective,
      fun _ => rfl, fun _ => rfl, fun _ => Filter.Eventually.of_forall fun _ _ => rfl⟩,
    fun x => ?_⟩
  have h0 := hd1.2 x 0 (Metric.mem_closedBall_self zero_le_one)
  have hc : ∀ y : S.points, D.parametrized.disc y 0 = (y : S.surface.carrier) := fun y =>
    (congrArg (D.disc y) (mul_zero _)).trans (D.isMarkedDisc y).1
  exact ((congrArg d.1 (hc x)).symm.trans (h0.trans (hc _))).symm

section Map

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {Th : GraphTheory C} {e : ∀ S : DecoratedSurface C, Th.functor.obj ⟨S⟩ ≃ₗ[ℂ] obj S}

/-- **A cylinder of a morphism on the vectors**: on a surface without first cohomology it does to
the vectors what the morphism does in the model. -/
theorem map_cylinder_readVec (hZ : IsGraphFunctor obj map μ η)
    (he : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible) x,
      e T (Th.functor.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x) = (map M).hom (e S x))
    (M₀ : CGP.UnitBall.Model) (hθ : RespectsEval θ Th) (hproj : AllProjective C)
    (hS : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (P : StandardSphere D.parametrized n) (f : Morphism D.parametrized D.parametrized)
    (hw : f.weight = 0) {h : DiscHomeo f.perm} (hh : Quot.mk _ h = f.isotopyClass)
    {d : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hpres : S.surface.orientation.Preserves S.surface.orientation d)
    (hd : D.model.Represents D.model h d) (δ : SurfaceDecoration S) (c c' : S.points → C)
    (hc : ∀ i, c i = c' (f.perm i))
    {M : DecoratedCobordism (δ.decorate c univ) (δ.decorate c' univ)}
    (hM : M.IsMappingCylinder d) {B : DecoratedCobordism (D.model.decorate c) (δ.decorate c univ)}
    (hB : B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    {B' : DecoratedCobordism (D.model.decorate c') (δ.decorate c' univ)}
    (hB' : B'.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => c (P.order k)))
    (v : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => c' (P.order k)))
    (key : Th.functor.map (cylinderMor (wordModel P) (wordModel P) f c')
        (placedVec M₀ hθ hproj P (fun i => c' (f.perm i)) _
          (boundary_wordRow_ofFn P fun i => c' (f.perm i))
          (u ≫ eqToHom (congrArg tensorWord
            (congrArg List.ofFn (funext fun k => hc (P.order k)))))) =
      placedVec M₀ hθ hproj P c' _ (boundary_wordRow_ofFn P c') v) :
    (map M).hom ((map B).hom (e _ (D.readVec M₀ hθ hproj P c u))) =
      (map B').hom (e _ (D.readVec M₀ hθ hproj P c' v)) := by
  obtain rfl : c = fun i => c' (f.perm i) := funext hc
  simp only [eqToHom_refl, Category.comp_id] at key
  have hsub : ∀ L L' : Submodule ℝ
      (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1), L = L' :=
    fun L L' => Submodule.ext fun x => by rw [Subsingleton.elim x 0]; simp
  obtain ⟨N, hN⟩ := IsWeightedCylinder.exists_of_image_marks
    (S := D.model.decorate fun i => c' (f.perm i)) (T := D.model.decorate c') hd.preserves
    (hd.image_marks c') f.weight
  have hNcyl : N.IsMappingCylinder d := by
    have h1 := hN.1
    have h2 : N.weight = 0 := hN.2.trans hw
    rwa [show ({ N with weight := 0 } : DecoratedCobordism _ _) = N by
      cases N; cases h2; rfl] at h1
  obtain ⟨Y, hY, hYe⟩ := comp_of_sameRays
    (R := D.model.decorate fun i => c' (f.perm i)) (S := δ.decorate (fun i => c' (f.perm i)) univ)
    (T := δ.decorate c' univ) (g := d) hpres (hsub _ _) (sameRays_of_isMappingCylinder hM) hZ
    (f := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (φ := map B) (ψ := map M)
    ⟨B, hB, rfl⟩ ⟨M, hM, rfl⟩
  obtain ⟨Y', hY', hYe'⟩ := comp_of_sameRays
    (R := D.model.decorate fun i => c' (f.perm i)) (S := D.model.decorate c')
    (T := δ.decorate c' univ) (g := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    (Manifold.Orientation.Preserves.id _) (hsub _ _) (sameRays_of_isMappingCylinder hB') hZ
    (f := d) (φ := map N) (ψ := map B') ⟨N, hNcyl, rfl⟩ ⟨B', hB', rfl⟩
  have hde : (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).trans d =
      d.trans (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) := Diffeomorph.ext fun _ => rfl
  have hcomp : map B ≫ map M = map N ≫ map B' :=
    hYe.symm.trans ((map_eq_of_isMappingCylinder hZ hY (hde ▸ hY')).trans hYe')
  refine (congrArg (fun a => a.hom (e _ (D.readVec M₀ hθ hproj P (fun i => c' (f.perm i)) u)))
    hcomp).trans ?_
  show (map B').hom ((map N).hom (e _ _)) = _
  refine congrArg (map B').hom ((he N hN.isAdmissible _).symm.trans (congrArg (e _) ?_))
  rw [← cylinderMor_eq_homMk (X := D.model) (Y := D.model) f c' hh hd hN]
  exact map_readVec M₀ hθ hproj P P f c' key

end Map

end DiscFamily

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ} {Λ : Type}
  [ModularFunctor.LabelSet Λ] [Finite Λ] {col : Λ → C} {V : BordismB.ModularFunctor Λ}

/-- The exchange of two neighbours among the first numbers. -/
theorem val_swap_succ {n p : ℕ} (hp : p + 1 < n) (a : Fin n) :
    ((_root_.Equiv.swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, hp⟩ a : Fin n) : ℕ) =
      _root_.Equiv.swap p (p + 1) (a : ℕ) := by
  rw [_root_.Equiv.swap_apply_def, _root_.Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff]

omit [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [ModularFunctor.LabelSet Λ] [Finite Λ] in
/-- The colours of the standard points in the order of the model. -/
theorem ofFn_label_order {m : ℕ} {F : DiscFamily (standardSphere (m + 1))}
    {P : StandardSphere F.parametrized (m + 1)}
    (hP : ∀ k, P.order k = standardNumbering (m + 1) k.rev) (l : Fin (m + 1) → Λ) :
    (List.ofFn fun k => col ((standardLabeled l).label (P.order k))) =
      List.ofFn fun k : Fin (m + 1) => col (l k.rev) := by
  refine congrArg List.ofFn (funext fun k => congrArg col ?_)
  show l ((standardNumbering (m + 1)).symm _) = _
  rw [hP, _root_.Equiv.symm_apply_apply]

/-- The readings `R` of the standard spheres follow the motions: a morphism given by the end of a
homotopy which moves the discs rigidly acts on them as its start acts on the balls at the
words. -/
def FollowsMotions {Th : GraphTheory C} (hev : RespectsEval θ Th) (hproj : AllProjective C)
    (M₀ : CGP.UnitBall.Model) {m : ℕ} {F : DiscFamily (standardSphere (m + 1))}
    {P : StandardSphere F.parametrized (m + 1)}
    (hw : ∀ l : Fin (m + 1) → Λ,
      (List.ofFn fun k => col ((standardLabeled l).label (P.order k))) =
        List.ofFn fun k : Fin (m + 1) => col (l k.rev))
    (R : ∀ l : Fin (m + 1) → Λ, V.obj (standardLabeled l) ≃ₗ[ℂ]
      (𝟙_ C ⟶ tensorWord (List.ofFn fun k : Fin (m + 1) => col (l k.rev)))) : Prop :=
  ∀ (l l' : Fin (m + 1) → Λ) (g : standardLabeled l ⟶ standardLabeled l')
    (d : MarkedSurface.Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))),
    g.toMorphism.isotopyClass = Quot.mk _ d → g.toMorphism.weight = 0 →
    ∀ (f : Morphism F.parametrized F.parametrized), f.weight = 0 →
    ∀ (h : DiscHomeo f.perm), Quot.mk _ h = f.isotopyClass →
    F.model.Represents F.model h d.1 →
    (∀ x : (standardSphere (m + 1)).points,
      @Subtype.val _ (· ∈ (standardSphere (m + 1)).points) (f.perm x) = d.1 x) →
    ∃ hc : ∀ i, col ((standardLabeled l).label i) = col ((standardLabeled l').label (f.perm i)),
      ∀ u v, Th.functor.map (cylinderMor (wordModel P) (wordModel P) f
          fun i => col ((standardLabeled l').label i))
        (placedVec M₀ hev hproj P (fun i => col ((standardLabeled l').label (f.perm i))) _
          (boundary_wordRow_ofFn P fun i => col ((standardLabeled l').label (f.perm i)))
          (u ≫ eqToHom (congrArg tensorWord
            (congrArg List.ofFn (funext fun k => hc (P.order k)))))) =
        placedVec M₀ hev hproj P (fun i => col ((standardLabeled l').label i)) _
          (boundary_wordRow_ofFn P fun i => col ((standardLabeled l').label i)) v →
        ∀ w, R l w = u ≫ eqToHom (congrArg tensorWord (hw l)) →
          R l' (V.map g w) = v ≫ eqToHom (congrArg tensorWord (hw l'))

section Moves

variable {Th : GraphTheory C} {hev : RespectsEval θ Th} {hproj : AllProjective C}
  {M₀ : CGP.UnitBall.Model} {m : ℕ} {F : DiscFamily (standardSphere (m + 1))}
  {P : StandardSphere F.parametrized (m + 1)}
  {hw : ∀ l : Fin (m + 1) → Λ,
    (List.ofFn fun k => col ((standardLabeled l).label (P.order k))) =
      List.ofFn fun k : Fin (m + 1) => col (l k.rev)}
  {R : ∀ l : Fin (m + 1) → Λ, V.obj (standardLabeled l) ≃ₗ[ℂ]
    (𝟙_ C ⟶ tensorWord (List.ofFn fun k : Fin (m + 1) => col (l k.rev)))}
  {f : ℝ → ℝ}

/-- **The twist at a point after the first** is the twist of its letter. -/
theorem FollowsMotions.map_pointTurnHom (key : FollowsMotions hev hproj M₀ hw R)
    (hf : ContDiff ℝ ∞ f) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k)
    (hΦ : ∀ z : ℂ, P.model (z : OnePoint ℂ) = equatorChart (middleAngle (m + 1))
      (((-f z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I))
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z : ℂ => P.model (z : OnePoint ℂ)))
    (l : Fin (m + 1) → Λ) (j : Fin m) (A : List C) (X : C) (B : List C)
    (hs : (List.ofFn fun k : Fin (m + 1) => col (l k.rev)) = A ++ X :: B)
    (hlen : A.length = m - 1 - (j : ℕ)) (v : V.obj (standardLabeled l)) :
    R l (V.map (pointTurnHom l j.succ 1 0) v) = R l v ≫ eqToHom (congrArg tensorWord hs) ≫
      twistAt θ A X B ≫ eqToHom (congrArg tensorWord hs.symm) := by
  have hn₀ : m + 1 ≠ 0 := Nat.succ_ne_zero m
  obtain ⟨d, hiso, H, hHb, hH0, hH1, -, hH⟩ := exists_pointTurn_model hf hfd hfk hΦ hloc j
  obtain ⟨f', g', h', hrep, hfw, hg', -, hh', hR', hperm⟩ := F.exists_morphism_of_homotopy P d
    (_root_.Equiv.refl _) H hHb hH1 fun t a w hw => hH t a w hw
  obtain ⟨hc, hkey⟩ := key l l (pointTurnHom l j.succ 1 0) d
    (MarkedSurface.Morphism.mk_eq_mk_iff.2 hiso) rfl f' hfw h' hh' hR' hperm
  have hturn : P.IsTurnAt A.length g' := fun z =>
    (hg' _).trans ((hH0 z).trans (by rw [hlen]; rfl))
  have hcw := (congrArg List.ofFn (funext fun k => (hc (P.order k)).symm)).trans
    ((hw l).trans hs)
  set u := R l v ≫ eqToHom (congrArg tensorWord (hw l).symm) with hu
  rw [hkey u (u ≫ eqToHom (congrArg tensorWord ((hw l).trans hs)) ≫ twistAt θ A X B ≫
    eqToHom (congrArg tensorWord (hs.symm.trans (hw l).symm))) ?_ v (by simp [hu])]
  · simp only [hu, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  · rw [placedVec_eq_wordVec M₀ hev hproj P _ hn₀, placedVec_eq_wordVec M₀ hev hproj P _ hn₀,
      map_cylinderMor_twist M₀ hev hproj P A X B f' hrep hfw hturn
        (fun i => col ((standardLabeled l).label i)) hn₀ hcw (hs.symm.trans (hw l).symm)]
    simp only [Category.assoc, eqToHom_trans_assoc]

/-- **The half twist of two neighbours after the first point** is their braiding. -/
theorem FollowsMotions.map_halfTurn (key : FollowsMotions hev hproj M₀ hw R)
    (hf : ContDiff ℝ ∞ f) (hfd : ∀ t, 0 < deriv f t)
    (hfk : ∀ k : Fin (m + 1), f (2 * (k : ℕ)) = halfCoord (m + 1) k)
    (hΦ : ∀ z : ℂ, P.model (z : OnePoint ℂ) = equatorChart (middleAngle (m + 1))
      (((-f z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I))
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z : ℂ => P.model (z : OnePoint ℂ)))
    (hn : 2 ≤ m + 1) (l l' : Fin (m + 1) → Λ) (i : Fin (m - 1)) (A : List C) (X Y : C)
    (B : List C) (hl : ∀ a, l' (_root_.Equiv.swap (leftMark i).succ
      ((leftMark i).succ + 1) a) = l a)
    (hs : (List.ofFn fun k : Fin (m + 1) => col (l k.rev)) = A ++ X :: Y :: B)
    (ht : A ++ Y :: X :: B = List.ofFn fun k : Fin (m + 1) => col (l' k.rev))
    (hlen : A.length = m - 2 - (i : ℕ)) (v : V.obj (standardLabeled l)) :
    R l' (V.map (standardHom (halfTurn (m + 1) hn (leftMark i).succ) _
        (halfTurn_apply (m + 1) hn (leftMark i).succ) hl 0) v) =
      R l v ≫ eqToHom (congrArg tensorWord hs) ≫ braidAt A X Y B ≫
        eqToHom (congrArg tensorWord ht) := by
  have hn₀ : m + 1 ≠ 0 := Nat.succ_ne_zero m
  obtain ⟨d, hiso, H, hHb, hH0, hH1, -, hH⟩ := exists_halfTurn_model hf hfd hfk hΦ hloc hn i
  have hp : m - 2 - (i : ℕ) + 1 < m + 1 := by have := i.isLt; omega
  obtain ⟨f', g', h', hrep, hfw, hg', -, hh', hR', hperm⟩ := F.exists_morphism_of_homotopy P d
    (_root_.Equiv.swap (⟨m - 2 - (i : ℕ), by omega⟩ : Fin (m + 1)) ⟨m - 2 - (i : ℕ) + 1, hp⟩)
    H hHb hH1 fun t a w hw => by
      have h := hH t a w hw
      rw [← val_swap_succ hp] at h
      exact h
  obtain ⟨hc, hkey⟩ := key l l' (standardHom (halfTurn (m + 1) hn (leftMark i).succ) _
    (halfTurn_apply (m + 1) hn (leftMark i).succ) hl 0) d
    (MarkedSurface.Morphism.mk_eq_mk_iff.2 hiso) rfl f' hfw h' hh' hR' hperm
  have htw : P.IsHalfTwistAt P A.length g' := fun z =>
    (hg' _).trans ((hH0 z).trans (by rw [hlen]; rfl))
  have hcw := (congrArg List.ofFn (funext fun k => (hc (P.order k)).symm)).trans
    ((hw l).trans hs)
  set u := R l v ≫ eqToHom (congrArg tensorWord (hw l).symm) with hu
  rw [hkey u (u ≫ eqToHom (congrArg tensorWord ((hw l).trans hs)) ≫ braidAt A X Y B ≫
    eqToHom (congrArg tensorWord (ht.trans (hw l').symm))) ?_ v (by simp [hu])]
  · simp only [hu, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  · rw [placedVec_eq_wordVec M₀ hev hproj P _ hn₀, placedVec_eq_wordVec M₀ hev hproj P _ hn₀,
      map_cylinderMor_braiding M₀ hev hproj P P A X Y B f' hrep hfw htw
        (fun i => col ((standardLabeled l').label i)) hn₀ hcw (ht.trans (hw l').symm)]
    simp only [Category.assoc, eqToHom_trans_assoc]

end Moves

section Readings

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [Fintype (TensorCat.SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ} {col : Λ → C}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {δ : ∀ S, SurfaceDecoration S}
  {e : ∀ X : Labeled Λ, V.obj X ≃ₗ[ℂ] obj (decorationOf δ col X)}
  {Th : GraphTheory C} {Inv : InvariantData θ}
  {e₁ : ∀ S : DecoratedSurface C, Th.functor.obj ⟨S⟩ ≃ₗ[ℂ] obj S}

/-- **Readings by the balls at the words.**  For the data of the functor and a model of the standard
sphere with its points from the last to the first: readings which follow the motions and whose
inverses are the cylinders of the discs on the vectors of the model. -/
theorem exists_readings (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hG : ReshetikhinTuraev.IsGraphTQFT ℂ θ r obj map μ η)
    (hmor : ∀ (X Y : Labeled Λ) (g : X ⟶ Y),
      ∃ M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y),
        IsMorphismCobordism δ col g M ∧ ∀ x, e Y (V.map g x) = (map M).hom (e X x))
    (hT : HasInvariantValue Inv r Th)
    (he : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible) x,
      e₁ T (Th.functor.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x) = (map M).hom (e₁ S x))
    (hev : RespectsEval θ Th) (hproj : AllProjective C) (M₀ : CGP.UnitBall.Model) {m : ℕ}
    {F : DiscFamily (standardSphere (m + 1))} {P : StandardSphere F.parametrized (m + 1)}
    (hP : ∀ k, P.order k = standardNumbering (m + 1) k.rev) :
    ∃ R : ∀ l : Fin (m + 1) → Λ, V.obj (standardLabeled l) ≃ₗ[ℂ]
        (𝟙_ C ⟶ tensorWord (List.ofFn fun k : Fin (m + 1) => col (l k.rev))),
      FollowsMotions hev hproj M₀ (ofFn_label_order hP) R ∧
      ∀ (l : Fin (m + 1) → Λ)
        (B : DecoratedCobordism (F.model.decorate fun x => col ((standardLabeled l).label x))
          (decorationOf δ col (standardLabeled l))),
        B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (standardSphere (m + 1)).surface.carrier ∞) →
        ∀ u, e (standardLabeled l) ((R l).symm
            (u ≫ eqToHom (congrArg tensorWord (ofFn_label_order hP l)))) =
          (map B).hom (e₁ _
            (F.readVec M₀ hev hproj P (fun x => col ((standardLabeled l).label x)) u)) := by
  have hS : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (standardSphere (m + 1)).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  let c : (Fin (m + 1) → Λ) → (standardSphere (m + 1)).points → C :=
    fun l p => col ((standardLabeled l).label p)
  choose B hB using fun l => F.exists_cylinder_symm (δ (standardSphere (m + 1))) (c l)
  choose A hA using fun l => F.exists_cylinder (δ (standardSphere (m + 1))) (c l)
  have hAB := fun l => F.map_comp_cylinders hG.1 (δ (standardSphere (m + 1))) (c l) (hA l) (hB l)
  have hw : ∀ l, (List.ofFn fun k => c l (P.order k)) =
      List.ofFn fun k : Fin (m + 1) => col (l k.rev) := fun l => ofFn_label_order hP l
  let iB : ∀ l, obj (F.model.decorate (c l)) ≅ obj (decorationOf δ col (standardLabeled l)) :=
    fun l => ⟨map (B l), map (A l), (hAB l).2, (hAB l).1⟩
  let R₀ : ∀ l, (𝟙_ C ⟶ tensorWord (List.ofFn fun k => c l (P.order k))) ≃ₗ[ℂ]
      V.obj (standardLabeled l) := fun l =>
    (LinearEquiv.ofBijective _ (F.bijective_readVec hθ hr hT M₀ hev hproj P (c l))).trans
      ((e₁ _).trans ((iB l).toLinearEquiv.trans (e (standardLabeled l)).symm))
  let R : ∀ l, V.obj (standardLabeled l) ≃ₗ[ℂ]
      (𝟙_ C ⟶ tensorWord (List.ofFn fun k : Fin (m + 1) => col (l k.rev))) := fun l =>
    (R₀ l).symm.trans (Linear.homCongr ℂ (Iso.refl _) (eqToIso (congrArg tensorWord (hw l))))
  have hRapp : ∀ l (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => c l (P.order k))),
      R l (R₀ l u) = u ≫ eqToHom (congrArg tensorWord (hw l)) := fun l u => by
    simp [R, Linear.homCongr_apply]
  have he₀ : ∀ l u, e (standardLabeled l) (R₀ l u) =
      (map (B l)).hom (e₁ _ (F.readVec M₀ hev hproj P (c l) u)) := fun l u => by
    simp [R₀, iB]
    rfl
  -- a morphism which is a motion of the model
  have hmove : ∀ (l l' : Fin (m + 1) → Λ) (g : standardLabeled l ⟶ standardLabeled l')
      (d : MarkedSurface.Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))),
      g.toMorphism.isotopyClass = Quot.mk _ d → g.toMorphism.weight = 0 →
      ∀ (f : Morphism F.parametrized F.parametrized), f.weight = 0 →
      ∀ (h : DiscHomeo f.perm), Quot.mk _ h = f.isotopyClass →
      F.model.Represents F.model h d.1 →
      (∀ x : (standardSphere (m + 1)).points,
        @Subtype.val _ (· ∈ (standardSphere (m + 1)).points) (f.perm x) = d.1 x) →
      ∃ hc : ∀ i, c l i = c l' (f.perm i), ∀ u v,
        Th.functor.map (cylinderMor (wordModel P) (wordModel P) f (c l'))
            (placedVec M₀ hev hproj P (fun i => c l' (f.perm i)) _
              (boundary_wordRow_ofFn P fun i => c l' (f.perm i))
              (u ≫ eqToHom (congrArg tensorWord
                (congrArg List.ofFn (funext fun k => hc (P.order k)))))) =
          placedVec M₀ hev hproj P (c l') _ (boundary_wordRow_ofFn P (c l')) v →
        V.map g (R₀ l u) = R₀ l' v := by
    intro l l' g d hg hgw f hfw h hh hrep hperm
    have hc : ∀ i, c l i = c l' (f.perm i) := fun i => by
      have hl := g.preservesLabels d hg.symm i
      refine congrArg col (hl.symm.trans (congrArg _ (Subtype.ext ?_)))
      exact (hperm i).symm
    refine ⟨hc, fun u v key => (e _).injective ?_⟩
    obtain ⟨M, ⟨hMw, h', hh', hcyl⟩, hMe⟩ := hmor _ _ g
    have hw0 : M.weight = 0 := by rw [hMw, hgw]; rfl
    obtain ⟨a, ha, hfig, -⟩ := isMappingCylinder_of_isotopic
      (MarkedSurface.Morphism.mk_eq_mk_iff.1 (hh'.trans hg)) hcyl
    rw [hMe, he₀, he₀]
    exact F.map_cylinder_readVec hG.1 he M₀ hev hproj hS P f hfw hh d.2.1 hrep
      (δ (standardSphere (m + 1))) (c l) (c l') hc (M := M) ⟨a, ha, hfig, hw0⟩ (hB l) (hB l') u v
      key
  refine ⟨R, fun l l' g d hg hgw f' hfw h hh hrep hperm => ?_, fun l B' hB' u => ?_⟩
  · obtain ⟨hc, key⟩ := hmove l l' g d hg hgw f' hfw h hh hrep hperm
    refine ⟨hc, fun u v huv w hR => ?_⟩
    obtain rfl : w = R₀ l u := (R l).injective (hR.trans (hRapp l u).symm)
    rw [key u v huv, hRapp]
  · rw [← hRapp, LinearEquiv.symm_apply_apply, he₀, map_eq_of_isMappingCylinder hG.1 hB' (hB l)]
    rfl

end Readings

/-- **The readings of the standard spheres with `m + 1` points**: the twist at a point after the
first is the twist of its letter, the half twist of two of them the braiding. -/
theorem exists_readouts (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ) (hV : IsTuraevModularFunctor θ r col V) (m : ℕ) :
    ∃ R : ∀ l : Fin (m + 1) → Λ, V.obj (standardLabeled l) ≃ₗ[ℂ]
        (𝟙_ C ⟶ tensorWord (List.ofFn fun k : Fin (m + 1) => col (l k.rev))),
      (∀ (l : Fin (m + 1) → Λ) (j : Fin m) (A : List C) (X : C) (B : List C)
          (hs : (List.ofFn fun k : Fin (m + 1) => col (l k.rev)) = A ++ X :: B)
          (_ : A.length = m - 1 - (j : ℕ)) (v : V.obj (standardLabeled l)),
        R l (V.map (pointTurnHom l j.succ 1 0) v) = R l v ≫ eqToHom (congrArg tensorWord hs) ≫
          twistAt θ A X B ≫ eqToHom (congrArg tensorWord hs.symm)) ∧
      ∀ (hn : 2 ≤ m + 1) (l l' : Fin (m + 1) → Λ) (i : Fin (m - 1)) (A : List C) (X Y : C)
          (B : List C) (hl : ∀ a, l' (_root_.Equiv.swap (leftMark i).succ
            ((leftMark i).succ + 1) a) = l a)
          (hs : (List.ofFn fun k : Fin (m + 1) => col (l k.rev)) = A ++ X :: Y :: B)
          (ht : A ++ Y :: X :: B = List.ofFn fun k : Fin (m + 1) => col (l' k.rev))
          (_ : A.length = m - 2 - (i : ℕ)) (v : V.obj (standardLabeled l)),
        R l' (V.map (standardHom (halfTurn (m + 1) hn (leftMark i).succ) _
            (halfTurn_apply (m + 1) hn (leftMark i).succ) hl 0) v) =
          R l v ≫ eqToHom (congrArg tensorWord hs) ≫ braidAt A X Y B ≫
            eqToHom (congrArg tensorWord ht) := by
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨ab, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let _ := @Fintype.ofFinite _ hθ.2.1
  obtain ⟨obj, map, μ, η, hG, δ, e, φ, hmor, -, -⟩ := hV
  obtain ⟨Th, Inv, e₁, hT, he, -, -⟩ := exists_graphTheory_of_isGraphTQFT hθ hr hG
  obtain ⟨M₀⟩ := CGP.UnitBall.nonempty_model
  obtain ⟨F, P, hP, -, -, hloc, f, hf, hfd, hfk, hΦ⟩ := exists_standardStructure (m + 1)
  obtain ⟨R, key, -⟩ := exists_readings hθ hr hG hmor hT he (hT.respectsEval hθ)
    (allProjective hθ) M₀ hP
  exact ⟨R, key.map_pointTurnHom hf hfd hfk hΦ hloc, key.map_halfTurn hf hfd hfk hΦ hloc⟩

end FarTopology.ConformalBlocks.Skein

end
