import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionHomotopy
import Mathlib.Topology.CompactOpen

/-!
# The smash product of a space with a disjoint base point and a based space

For a space `Z` and a based space `Y` the half smash product `Z₊ ∧ Y` is `Z × Y` with a further
point, in which that point and all the points over the base point of `Y` are identified. It is
functorial in `Z`, and homotopic maps of `Z` induce based homotopic maps.

## Main definitions

* `Canon.StableHomotopy.halfSmash`, with `Canon.StableHomotopy.HalfSmash.lift` and
  `Canon.StableHomotopy.HalfSmash.liftProd` for the maps out of it and out of its cylinder.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval

variable (Z : Type) [TopologicalSpace Z] {Y : TopCat.{0}} (y₀ : Y)

/-- The points of `Z × Y` and the further point that become the base point. -/
def HalfSmashCollapsed (a : (Z × Y) ⊕ PUnit.{1}) : Prop :=
  Sum.elim (fun p => p.2 = y₀) (fun _ => True) a

/-- The half smash product `Z₊ ∧ Y`. -/
abbrev halfSmash : TopCat.{0} :=
  TopCat.of (Quot fun a b => HalfSmashCollapsed Z y₀ a ∧ HalfSmashCollapsed Z y₀ b)

namespace HalfSmash

/-- The base point of the half smash product. -/
def base : halfSmash Z y₀ :=
  Quot.mk _ (.inr PUnit.unit)

/-- The point of the half smash product of a pair. -/
def mk : C(Z × Y, halfSmash Z y₀) :=
  ⟨fun p => Quot.mk _ (.inl p), continuous_quot_mk.comp continuous_inl⟩

variable {Z y₀} {Z' : Type} [TopologicalSpace Z'] {Z'' : Type} [TopologicalSpace Z'']
  {W : Type} [TopologicalSpace W]

/-- The pairs over the base point are the base point. -/
theorem mk_base (z : Z) : mk Z y₀ (z, y₀) = base Z y₀ :=
  Quot.sound ⟨rfl, trivial⟩

/-- A property of the half smash product holds everywhere when it holds at pairs and at the base
point. -/
theorem induction {P : halfSmash Z y₀ → Prop} (pair : ∀ p, P (mk Z y₀ p))
    (point : P (base Z y₀)) (c : halfSmash Z y₀) : P c := by
  obtain ⟨p | ⟨⟩⟩ := c
  exacts [pair p, point]

/-- A map out of the half smash product. -/
def lift (F : C(Z × Y, W)) (w : W) (h : ∀ z, F (z, y₀) = w) : C(halfSmash Z y₀, W) where
  toFun := Quot.lift (Sum.elim F fun _ => w) (by
    have e : ∀ a, HalfSmashCollapsed Z y₀ a → Sum.elim F (fun _ => w) a = w := by
      rintro (⟨z, y⟩ | ⟨⟩) ha
      · exact (congrArg (fun y => F (z, y)) ha).trans (h z)
      · rfl
    exact fun a b hab => (e a hab.1).trans (e b hab.2).symm)
  continuous_toFun := continuous_quot_lift _
    (continuous_sumElim.2 ⟨F.continuous, continuous_const⟩)

/-- A map out of the cylinder on the half smash product. -/
def liftProd (F : C((Z × Y) × I, W)) (w : C(I, W)) (h : ∀ z s, F ((z, y₀), s) = w s) :
    C(halfSmash Z y₀ × I, W) :=
  (lift F.curry w fun z => ContinuousMap.ext (h z)).uncurry

variable (y₀) in
/-- A map of the first factor, on half smash products. -/
def map (f : C(Z, Z')) : C(halfSmash Z y₀, halfSmash Z' y₀) :=
  lift ((mk Z' y₀).comp (f.prodMap (ContinuousMap.id Y))) (base Z' y₀) fun z => mk_base (f z)

theorem map_base (f : C(Z, Z')) : map y₀ f (base Z y₀) = base Z' y₀ := rfl

theorem map_id : map y₀ (ContinuousMap.id Z) = ContinuousMap.id (halfSmash Z y₀) :=
  ContinuousMap.ext fun c => by induction c using HalfSmash.induction <;> rfl

theorem map_comp (f : C(Z, Z')) (g : C(Z', Z'')) :
    (map y₀ g).comp (map y₀ f) = map y₀ (g.comp f) :=
  ContinuousMap.ext fun c => by induction c using HalfSmash.induction <;> rfl

/-- Homotopic maps induce based homotopic maps of half smash products. -/
theorem map_homotopicRel {f g : C(Z, Z')} (h : f.Homotopic g) :
    (map y₀ f).HomotopicRel (map y₀ g) {base Z y₀} := by
  obtain ⟨H⟩ := h
  let K : C(halfSmash Z y₀ × I, halfSmash Z' y₀) :=
    liftProd ⟨fun q => mk Z' y₀ (H (q.2, q.1.1), q.1.2),
        (mk Z' y₀).continuous.comp ((H.continuous.comp
          (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
            (continuous_snd.comp continuous_fst))⟩
      (ContinuousMap.const I (base Z' y₀)) fun _ _ => mk_base _
  exact ⟨{
    toFun := fun q => K (q.2, q.1)
    continuous_toFun := K.continuous.comp continuous_swap
    map_zero_left := fun c => by
      induction c using HalfSmash.induction with
      | pair p => exact congrArg (fun z => mk Z' y₀ (z, p.2)) (H.apply_zero p.1)
      | point => rfl
    map_one_left := fun c => by
      induction c using HalfSmash.induction with
      | pair p => exact congrArg (fun z => mk Z' y₀ (z, p.2)) (H.apply_one p.1)
      | point => rfl
    prop' := fun t c hc => by
      rw [Set.mem_singleton_iff] at hc
      subst hc
      rfl }⟩

end HalfSmash

end StableHomotopy

end Canon

end
