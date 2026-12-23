import Canon.Other.Proofs.StableHomotopy.HomotopyPullback
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreNull
import Canon.Other.Proofs.Lemmas.StableHomotopy.PointSpectrum
import Canon.Other.Proofs.Lemmas.StableHomotopy.Shift

/-!
# Spans over the twist with points for corners

On the span `γ P ⟵ γ Ω T ⟶ pt`, with `P` the based paths, the two corners have one class each
and the homotopy pullback keeps the loops of the Hermitian side. They are detected by the iterated
homotopy fibre of the legs, which turns weak equivalences of spans into stable equivalences.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open CategoryTheory Topology.Homotopy Spectrum

/-- A map between Borel spectra with trivial stable homotopy is a weak equivalence. -/
theorem mem_of_subsingleton {A B : BorelSpectrum TwoGroup} (φ : A ⟶ B)
    (hA : ∀ k, Subsingleton (A.V.StableHomotopyGroup k))
    (hB : ∀ k, Subsingleton (B.V.StableHomotopyGroup k)) : borelEquivalences TwoGroup φ :=
  fun k => ⟨fun a b _ => (hA k).elim a b,
    fun b => ⟨StableHomotopyGroup.mk ⟨(-k).toNat, k.toNat, by omega, GenLoop.const⟩,
      (hB k).elim _ b⟩⟩

/-- The twist of a spectrum with trivial stable homotopy has trivial stable homotopy. -/
theorem subsingleton_twist {E : Spectrum} (h : ∀ k, Subsingleton (E.StableHomotopyGroup k))
    (k : ℤ) :
    Subsingleton ((gammaTwistFunctor.obj E).V.StableHomotopyGroup k) :=
  @Equiv.subsingleton _ _ (((E.shift 1).loopHomotopyEquiv k).trans (E.shiftHomotopyEquiv 1 _))
    (h _)

/-- The based paths of a spectrum, as the fibre of its identity. -/
abbrev pathSpectrum (T : Spectrum) : Spectrum := homotopyFibre (𝟙 T)

/-- The span `γ P ⟵ γ Ω T ⟶ pt`, with `P` the based paths of `T`. -/
abbrev loopSpan (T : Spectrum) : PositivitySpan gammaTwistFunctor where
  bulk := gammaTwistFunctor.obj (pathSpectrum T)
  boundary := gammaTwistFunctor.obj T.loop
  positive := pointSpectrum
  incl := gammaTwistFunctor.map (fibreBoundary (𝟙 T))
  proj := gammaTwistFunctor.map (trivialMap _ _)

/-- There is one class on the bulk of the loop span. -/
theorem subsingleton_loopSpan_bulk (T : Spectrum) (Z : BorelSpectrum TwoGroup) :
    Subsingleton (BorelHomotopyClasses (loopSpan T).bulk Z) := by
  refine ⟨fun u v => ?_⟩
  let i : pointTwist ⟶ (loopSpan T).bulk := gammaTwistFunctor.map (trivialMap _ _)
  have hi : borelEquivalences TwoGroup i := mem_of_subsingleton i
    (subsingleton_twist fun k => subsingleton_levelZeroSpectrum _ _ k)
    (subsingleton_twist (subsingleton_stableHomotopy_fibre_id _))
  have : IsIso ((borelEquivalences TwoGroup).Q.map i) := MorphismProperty.Q_inverts _ _ hi
  exact (cancel_epi ((borelEquivalences TwoGroup).Q.map i)).1
    ((subsingleton_fromPointTwist Z).elim _ _)

/-- A map of spans commutes with the legs out of the fibre of the inclusion. -/
theorem legs_comm {X Y : PositivitySpan gammaTwistFunctor} (f : X ⟶ Y) :
    (fibreProjection X.incl.hom ≫ X.proj.hom) ≫ (gammaTwistFunctor.map f.positive).hom =
      fibreMap f.boundary.hom f.bulk.hom (congrArg Action.Hom.hom f.incl_comm) ≫
        fibreProjection Y.incl.hom ≫ Y.proj.hom :=
  congrArg (fibreProjection X.incl.hom ≫ ·) (congrArg Action.Hom.hom f.proj_comm)

/-- The fibre of the projection of the fibre of the inclusion to the positive side. -/
def loopFunctor : PositivitySpan gammaTwistFunctor ⥤ Spectrum where
  obj X := homotopyFibre (fibreProjection X.incl.hom ≫ X.proj.hom)
  map f := fibreMap
    (fibreMap f.boundary.hom f.bulk.hom (congrArg Action.Hom.hom f.incl_comm))
    (gammaTwistFunctor.map f.positive).hom (legs_comm f)
  map_id X := Spectrum.Hom.ext (funext fun j => ContinuousMap.ext fun _ =>
    Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ =>
      congrArg (fun f : gammaTwistFunctor.obj X.positive ⟶ _ => f.hom.app j _)
        (gammaTwistFunctor.map_id X.positive))))
  map_comp f g := Spectrum.Hom.ext (funext fun j => ContinuousMap.ext fun _ =>
    Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ =>
      congrArg (fun f : gammaTwistFunctor.obj _ ⟶ _ => f.hom.app j _)
        (gammaTwistFunctor.map_comp f.positive g.positive))))

/-- The loop functor turns weak equivalences of spans into stable equivalences. -/
theorem loopFunctor_mem {X Y : PositivitySpan gammaTwistFunctor} (f : X ⟶ Y)
    (hf : PositivitySpan.weakEquivalences gammaTwistFunctor (borelEquivalences TwoGroup)
      stableEquivalences f) : stableEquivalences (loopFunctor.map f) :=
  fibreMap_mem (legs_comm f)
    (fibreMap_mem (congrArg Action.Hom.hom f.incl_comm) hf.2.1 hf.1)
    (gammaTwistFunctor_map_mem hf.2.2)

/-- The map to the second leg, for the fibre of the identity of a spectrum. -/
abbrev constantLeg (E : Spectrum) : homotopyFibre (𝟙 E) ⟶ E := fibreProjection (𝟙 E) ≫ 𝟙 E

/-- The loop of a point of the iterated fibre of a constant span: out by the first path, back by
the second. -/
def loopAt (E : Spectrum) (j : ℕ) (q : FibreSpace (constantLeg E) j) :
    Path (E.base j) (E.base j) :=
  let p : FibreSpace (𝟙 E) j := q.1.1
  (⟨p.1.2, p.2.1, p.2.2⟩ : Path (E.base j) p.1.1).trans
    ⟨⟨fun t => q.1.2 (σ t), q.1.2.continuous.comp unitInterval.continuous_symm⟩,
      (congrArg q.1.2 unitInterval.symm_zero).trans q.2.2,
      (congrArg q.1.2 unitInterval.symm_one).trans q.2.1⟩

/-- The loops of the iterated fibre of a constant span, as a map of spectra. -/
def loopsOfConstant (E : Spectrum) : homotopyFibre (constantLeg E) ⟶ E.loop where
  app j := ⟨fun q : FibreSpace (constantLeg E) j => loopAt E j q, by
    have h₁ : Continuous fun q : FibreSpace (constantLeg E) j =>
        (show FibreSpace (𝟙 E) j from q.1.1) :=
      continuous_fst.comp continuous_subtype_val
    exact Path.continuous_uncurry_iff.1 (Path.trans_continuous_family _
      (Continuous.eval (f := fun z : FibreSpace (constantLeg E) j × I =>
          (show FibreSpace (𝟙 E) j from z.1.1.1).1.2)
        ((continuous_snd.comp continuous_subtype_val).comp (h₁.comp continuous_fst))
        continuous_snd) _
      (Continuous.eval (f := fun z : FibreSpace (constantLeg E) j × I => z.1.1.2)
        ((continuous_snd.comp continuous_subtype_val).comp continuous_fst)
        (unitInterval.continuous_symm.comp continuous_snd)))⟩
  map_base j := Path.ext (funext fun t => by
    show loopAt E j _ t = E.base j
    unfold loopAt
    rw [Path.trans_apply]; split_ifs <;> rfl)
  comm j s q := Path.ext (funext fun t => by
    show loopAt E (j + 1) _ t = E.structureMap j (s, loopAt E j q t)
    unfold loopAt
    rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> rfl)

variable (T : Spectrum)

/-- A point of the twist of `Ω T` with a time, cut off at that time: a point of the twist of the
based paths. -/
def cutTwist (j : ℕ) (w : (loopSpan T).boundary.V.space j × I) :
    (loopSpan T).bulk.V.space j :=
  ({ toFun := fun a => cutPoint (𝟙 T) w.2 (asPath (E := T) (asPath (E := T.loop.shift 1) w.1 a))
     continuous_toFun := (continuous_cutPoint (𝟙 T) (1 + j)).comp
       ((asPath (E := T.loop.shift 1) w.1).continuous.prodMk continuous_const)
     source' := by
       rw [(asPath (E := T.loop.shift 1) w.1).source]
       exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))
     target' := by
       rw [(asPath (E := T.loop.shift 1) w.1).target]
       exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl)) } :
    Path (((pathSpectrum T).shift 1).base j) (((pathSpectrum T).shift 1).base j))

/-- Cutting off in the twist is continuous. -/
theorem continuous_cutTwist (j : ℕ) : Continuous (cutTwist T j) :=
  Path.continuous_uncurry_iff.1 ((continuous_cutPoint (𝟙 T) (1 + j)).comp
    (f := fun q : ((loopSpan T).boundary.V.space j × I) × I =>
      (asPath (E := T) (asPath (E := T.loop.shift 1) q.1.1 q.2), q.1.2))
    ((Continuous.eval (f := fun q : ((loopSpan T).boundary.V.space j × I) × I =>
        asPath (E := T.loop.shift 1) q.1.1)
      (continuous_fst.comp continuous_fst) continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)))

/-- The boundary of the loop span in the iterated fibre: a loop with its cutting off, and the
constant path at the point. -/
def boundaryLift : (loopSpan T).boundary.V ⟶ loopFunctor.obj (loopSpan T) where
  app j := ⟨fun b : (loopSpan T).boundary.V.space j => (⟨((⟨(b,
        ⟨fun s => cutTwist T j (b, s),
          (continuous_cutTwist T j).comp (continuous_const.prodMk continuous_id)⟩),
      Path.ext (funext fun _ => Subtype.ext (Prod.ext (Path.source _) (ContinuousMap.ext fun t =>
        (congrArg _ (zero_mul t)).trans (Path.source _)))),
      Path.ext (funext fun _ => Subtype.ext (Prod.ext (Path.target _) (ContinuousMap.ext fun t =>
        congrArg _ (one_mul t))))⟩ : FibreSpace (loopSpan T).incl.hom j),
      ContinuousMap.const _ (pointTwist.V.base j)), rfl, (subsingleton_pointTwist j).elim _ _⟩ :
      FibreSpace (fibreProjection (loopSpan T).incl.hom ≫ (loopSpan T).proj.hom) j),
    (((continuous_id.prodMk (ContinuousMap.continuous_of_continuous_uncurry
      (fun b => (⟨fun s => cutTwist T j (b, s),
        (continuous_cutTwist T j).comp (continuous_const.prodMk continuous_id)⟩ :
          C(I, (loopSpan T).bulk.V.space j)))
      (continuous_cutTwist T j))).subtype_mk _).prodMk continuous_const).subtype_mk _⟩
  map_base _ := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ =>
    Path.ext rfl))) rfl)
  comm j _ _ := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ =>
    Path.ext rfl))) (ContinuousMap.ext fun _ => (subsingleton_pointTwist (j + 1)).elim _ _))

/-- The map of the loop span to the constant span by the endpoint in the bulk. -/
def endpointClass : loopSpan T ⟶ PositivitySpan.constant gammaTwistFunctor T where
  bulk := gammaTwistFunctor.map (fibreProjection (𝟙 T))
  boundary := gammaTwistFunctor.map (trivialMap _ _)
  positive := trivialMap _ _
  incl_comm := Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
    Path.ext rfl))
  proj_comm := Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
    Path.ext rfl))

/-- The trivial map of the loop span to the constant span. -/
def trivialClass : loopSpan T ⟶ PositivitySpan.constant gammaTwistFunctor T where
  bulk := gammaTwistFunctor.map (trivialMap _ _)
  boundary := gammaTwistFunctor.map (trivialMap _ _)
  positive := trivialMap _ _
  incl_comm := Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
    Path.ext rfl))
  proj_comm := Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
    Path.ext rfl))

/-- The two coordinates of a double loop exchanged. -/
def swapPath (j : ℕ) (z : (gammaTwistFunctor.obj T).V.loop.space j × I) :
    Path (T.base (1 + j)) (T.base (1 + j)) where
  toFun v := asPath (E := T.shift 1) (asPath (E := (gammaTwistFunctor.obj T).V) z.1 v) z.2
  continuous_toFun := Continuous.eval (F := Path ((T.shift 1).base j) ((T.shift 1).base j))
    (asPath (E := (gammaTwistFunctor.obj T).V) z.1).continuous continuous_const
  source' := by rw [(asPath (E := (gammaTwistFunctor.obj T).V) z.1).source]; rfl
  target' := by rw [(asPath (E := (gammaTwistFunctor.obj T).V) z.1).target]; rfl

/-- Exchanging coordinates is continuous. -/
theorem continuous_swapPath (j : ℕ) : Continuous (swapPath T j) :=
  Path.continuous_uncurry_iff.1
    (Continuous.eval (f := fun q : ((gammaTwistFunctor.obj T).V.loop.space j × I) × I =>
        asPath (E := T.shift 1) (asPath (E := (gammaTwistFunctor.obj T).V) q.1.1 q.2))
      (Continuous.eval (f := fun q : ((gammaTwistFunctor.obj T).V.loop.space j × I) × I =>
          asPath (E := (gammaTwistFunctor.obj T).V) q.1.1)
        (continuous_fst.comp continuous_fst) continuous_snd) (continuous_snd.comp continuous_fst))

/-- The loops of the twist of `T` as the twist of its loops. -/
def swapLoops : (gammaTwistFunctor.obj T).V.loop ⟶ (loopSpan T).boundary.V where
  app j := ⟨fun q : (gammaTwistFunctor.obj T).V.loop.space j =>
      ({ toFun := fun a => swapPath T j (q, a)
         continuous_toFun := (continuous_swapPath T j).comp (continuous_const.prodMk continuous_id)
         source' := Path.ext (funext fun _ => (asPath (E := T.shift 1) _).source)
         target' := Path.ext (funext fun _ => (asPath (E := T.shift 1) _).target) } :
        Path ((T.loop.shift 1).base j) ((T.loop.shift 1).base j)),
    Path.continuous_uncurry_iff.1 (continuous_swapPath T j)⟩
  map_base _ := Path.ext (funext fun _ => Path.ext (funext fun _ => rfl))
  comm _ _ _ := Path.ext (funext fun _ => Path.ext (funext fun _ => rfl))

/-- A loop traversed at speed between one and two, waiting at the base point afterwards. -/
def squeezePath (j : ℕ) (z : ((loopSpan T).boundary.V.space j × I) × I) :
    Path (T.base (1 + j)) (T.base (1 + j)) where
  toFun v := asPath (E := T) (asPath (E := T.loop.shift 1) z.1.1 z.2)
    (Set.projIcc 0 1 zero_le_one ((1 + (z.1.2 : ℝ)) * v))
  continuous_toFun :=
    (asPath (E := T) (asPath (E := T.loop.shift 1) z.1.1 z.2)).continuous.comp (by fun_prop)
  source' := (congrArg _ (Set.projIcc_of_le_left _ (by simp))).trans (Path.source _)
  target' := (congrArg _ (Set.projIcc_of_right_le _ (by simp; exact z.1.2.2.1))).trans
    (Path.target _)

/-- The squeezed loops depend continuously on the loop and the times. -/
theorem continuous_squeezePath (j : ℕ) : Continuous (squeezePath T j) :=
  Path.continuous_uncurry_iff.1
    (Continuous.eval (f := fun q : (((loopSpan T).boundary.V.space j × I) × I) × I =>
        asPath (E := T) (asPath (E := T.loop.shift 1) q.1.1.1 q.1.2))
      (Continuous.eval (f := fun q : (((loopSpan T).boundary.V.space j × I) × I) × I =>
          asPath (E := T.loop.shift 1) q.1.1.1)
        (continuous_fst.comp (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst))
      (show Continuous fun q : (((loopSpan T).boundary.V.space j × I) × I) × I =>
        Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (q.1.1.2 : ℝ)) * q.2) by fun_prop))

/-- The squeeze at a given time, on the boundary of the loop span. -/
def squeezeAt (j : ℕ) (z : (loopSpan T).boundary.V.space j × I) :
    (loopSpan T).boundary.V.space j :=
  ({ toFun := fun a => squeezePath T j (z, a)
     continuous_toFun := (continuous_squeezePath T j).comp (continuous_const.prodMk continuous_id)
     source' := Path.ext (funext fun v => by
       show asPath (E := T) (asPath (E := T.loop.shift 1) z.1 0) _ = _
       rw [(asPath (E := T.loop.shift 1) z.1).source]; rfl)
     target' := Path.ext (funext fun v => by
       show asPath (E := T) (asPath (E := T.loop.shift 1) z.1 1) _ = _
       rw [(asPath (E := T.loop.shift 1) z.1).target]; rfl) } :
    Path ((T.loop.shift 1).base j) ((T.loop.shift 1).base j))

/-- The squeeze is continuous in the loop and the time. -/
theorem continuous_squeezeAt (j : ℕ) : Continuous (squeezeAt T j) :=
  Path.continuous_uncurry_iff.1 (continuous_squeezePath T j)

/-- The squeeze, as a homotopy of maps of spectra. -/
def squeeze : (loopSpan T).boundary.V ⟶ (loopSpan T).boundary.V.paths where
  app j := ⟨fun b => (⟨fun t => squeezeAt T j (b, t),
      (continuous_squeezeAt T j).comp (continuous_const.prodMk continuous_id)⟩ :
        C(I, (loopSpan T).boundary.V.space j)),
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_squeezeAt T j)⟩
  map_base _ := ContinuousMap.ext fun _ => Path.ext (funext fun _ => Path.ext (funext fun _ => rfl))
  comm _ _ _ := ContinuousMap.ext fun _ =>
    Path.ext (funext fun _ => Path.ext (funext fun _ => rfl))

/-- The squeeze starts at the identity. -/
theorem squeeze_zero : squeeze T ≫ (loopSpan T).boundary.V.pathsEval 0 = 𝟙 _ :=
  Spectrum.Hom.ext (funext fun j => ContinuousMap.ext fun b =>
    Path.ext (funext fun a => Path.ext (funext fun v => by
      show asPath (E := T) (asPath (E := T.loop.shift 1) b a)
        (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + ((0 : I) : ℝ)) * v)) = _
      simp only [Set.Icc.coe_zero, add_zero, one_mul, Set.projIcc_val]
      rfl)))

/-- The squeeze ends at the class of the endpoint, read in the iterated fibre. -/
theorem squeeze_one : squeeze T ≫ (loopSpan T).boundary.V.pathsEval 1 =
    (boundaryLift T ≫ loopFunctor.map (endpointClass T) ≫
      loopsOfConstant (gammaTwistFunctor.obj T).V) ≫ swapLoops T :=
  Spectrum.Hom.ext (funext fun j => ContinuousMap.ext fun b =>
    Path.ext (funext fun a => Path.ext (funext fun v => by
      show asPath (E := T) (asPath (E := T.loop.shift 1) b a)
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + ((1 : I) : ℝ)) * v)) =
        asPath (E := T.shift 1) (loopAt (gammaTwistFunctor.obj T).V j
          ((loopFunctor.map (endpointClass T)).app j ((boundaryLift T).app j b)) v) a
      unfold loopAt
      rw [Path.trans_apply]
      split_ifs with hv
      · refine congrArg _ ?_
        simp only [Set.Icc.coe_one]
        exact (Set.projIcc_of_mem _ ⟨by linarith [v.2.1], by linarith⟩).trans
          (Subtype.ext (by norm_num))
      · rw [Set.projIcc_of_right_le _ (by simp only [Set.Icc.coe_one]; linarith [not_le.1 hv])]
        exact Path.target _)))

/-- The loop span of the suspended sphere spectrum has two classes into the constant span: the
endpoint and the trivial one. -/
theorem nontrivial_loopSpan :
    Nontrivial (HomotopyPullbackClasses (borelEquivalences TwoGroup) stableEquivalences
      (loopSpan (sphereSpectrum.shift 1)) (sphereSpectrum.shift 1)) := by
  let T := sphereSpectrum.shift 1
  let W := PositivitySpan.weakEquivalences gammaTwistFunctor (borelEquivalences TwoGroup)
    stableEquivalences
  refine ⟨W.Q.map (endpointClass T), W.Q.map (trivialClass T), fun h => ?_⟩
  let B := (loopSpan T).boundary.V
  let Φ : W.Localization ⥤ stableEquivalences.Localization :=
    Localization.Construction.lift (loopFunctor ⋙ stableEquivalences.Q)
      fun _ _ f hf => MorphismProperty.Q_inverts _ _ (loopFunctor_mem f hf)
  have hΦ : stableEquivalences.Q.map (loopFunctor.map (endpointClass T)) =
      stableEquivalences.Q.map (loopFunctor.map (trivialClass T)) :=
    (Category.id_comp _).symm.trans
      ((congrArg (fun u => Φ.map u) h).trans (Category.id_comp _))
  let ρ := loopsOfConstant (gammaTwistFunctor.obj T).V
  have hc : boundaryLift T ≫ loopFunctor.map (trivialClass T) ≫ ρ = trivialMap _ _ :=
    Spectrum.Hom.ext (funext fun j => ContinuousMap.ext fun q => Path.ext (funext fun t => by
      show Path.trans _ _ t = (gammaTwistFunctor.obj T).V.base j
      rw [Path.trans_apply]; split_ifs <;> exact Path.ext rfl))
  have hzero : stableEquivalences.Q.map (boundaryLift T ≫ loopFunctor.map (endpointClass T) ≫ ρ) =
      stableEquivalences.Q.map (trivialMap _ _) := by
    rw [← hc]
    exact (Functor.map_comp _ _ _).trans ((congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).trans
      ((congrArg (· ≫ _) hΦ).trans (Functor.map_comp _ _ _).symm))).trans
        (Functor.map_comp _ _ _).symm)
  have hid : stableEquivalences.Q.map (𝟙 B) = stableEquivalences.Q.map (trivialMap B B) := by
    rw [Q_map_eq_of_homotopy (squeeze T) (squeeze_zero T) (squeeze_one T), Functor.map_comp, hzero]
    exact Q_trivialMap_comp _
  have hsub : Subsingleton (B.StableHomotopyGroup 0) := ⟨fun a b => by
    have key : ∀ c, c = (0 : B.StableHomotopyGroup 0) := fun c => by
      have e' := congrArg (fun u => inducedMap u 0 c) hid
      simp only [inducedMap_Q, stableHomotopyMap_id, stableHomotopyMap_trivialMap] at e'
      exact e'
    rw [key a, key b]⟩
  have : Nontrivial (sphereSpectrum.StableHomotopyGroup 0) := ⟨⟨_, _, sphereClass_ne_base⟩⟩
  have : Nontrivial (B.StableHomotopyGroup 0) :=
    (((T.loop.shift 1).loopHomotopyEquiv 0).trans
      ((T.loop.shiftHomotopyEquiv 1 ((0 : ℤ) + 1)).trans
        ((T.loopHomotopyEquiv ((0 : ℤ) + 1 - (1 : ℕ))).trans
          ((sphereSpectrum.shiftHomotopyEquiv 1 ((0 : ℤ) + 1 - (1 : ℕ) + 1)).trans
            (Equiv.cast (congrArg sphereSpectrum.StableHomotopyGroup
              (show (0 : ℤ) + 1 - ((1 : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ) = 0 by norm_num))))))).nontrivial
  exact false_of_nontrivial_of_subsingleton (B.StableHomotopyGroup 0)

end StableHomotopy

end Canon

end
