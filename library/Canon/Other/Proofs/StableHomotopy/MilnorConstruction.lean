import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# Milnor's universal space of a compact group

The universal space `EG` is the infinite join `G * G * ⋯`: its points are sequences of points of
the cone on `G` whose heights add up to one and vanish from some index on. It depends functorially
on `G` and carries a free left action of `G`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open Set

variable {G K L : Type}

/-- The identification of all points of height zero in `I × G`. -/
def coneSetoid (G : Type) : Setoid (I × G) where
  r a b := a = b ∨ a.1 = 0 ∧ b.1 = 0
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.imp Eq.symm And.symm
      trans := fun h h' => by
        rcases h with rfl | h
        · exact h'
        · rcases h' with rfl | h'
          · exact Or.inr h
          · exact Or.inr ⟨h.1, h'.2⟩ }

/-- Identified points have the same height. -/
theorem coneSetoid_fst {a b : I × G} (h : coneSetoid G a b) : a.1 = b.1 := by
  rcases h with rfl | ⟨h₁, h₂⟩ <;> simp [*]

/-- A map of heights that fixes zero and a map of the bases respect the identification. -/
theorem coneSetoid_map {a b : I × G} (h : coneSetoid G a b) {u : I → I} (hu : u 0 = 0)
    (f : G → K) : coneSetoid K (u a.1, f a.2) (u b.1, f b.2) := by
  rcases h with rfl | ⟨h₁, h₂⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨by simp [h₁, hu], by simp [h₂, hu]⟩

/-- The cone on `G`, with the point of height zero as the vertex. -/
abbrev Cone (G : Type) := Quotient (coneSetoid G)

namespace Cone

/-- The point of height `t` over `g`. -/
def mk (t : I) (g : G) : Cone G := Quotient.mk _ (t, g)

theorem mk_zero (g h : G) : mk 0 g = mk 0 h := Quotient.sound (Or.inr ⟨rfl, rfl⟩)

theorem mk_eq_mk {t s : I} {g h : G} : mk t g = mk s h ↔ t = s ∧ (t = 0 ∨ g = h) := by
  refine ⟨fun e => ?_, ?_⟩
  · rcases Quotient.exact e with e | ⟨h₁, h₂⟩
    · cases e; exact ⟨rfl, Or.inr rfl⟩
    · exact ⟨h₁.trans h₂.symm, Or.inl h₁⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact mk_zero g h
    · rfl

/-- The height of a point of the cone. -/
def height : Cone G → I :=
  Quotient.lift Prod.fst fun _ _ h => coneSetoid_fst h

@[simp]
theorem height_mk (t : I) (g : G) : height (mk t g) = t := rfl

/-- The map of cones induced by a map. -/
def map (f : G → K) : Cone G → Cone K :=
  Quotient.map (fun a => (a.1, f a.2)) fun _ _ h => coneSetoid_map (u := id) h rfl f

@[simp]
theorem map_mk (f : G → K) (t : I) (g : G) : map f (mk t g) = mk t (f g) := rfl

@[simp]
theorem height_map (f : G → K) (x : Cone G) : height (map f x) = height x := by
  induction x using Quotient.inductionOn with | _ a => rfl

/-- Scaling the height of a point of the cone. -/
def scale (s : I) : Cone G → Cone G :=
  Quotient.map (fun a => (s * a.1, a.2)) fun _ _ h =>
    coneSetoid_map (u := (s * ·)) h (by simp) id

@[simp]
theorem scale_mk (s t : I) (g : G) : scale s (mk t g) = mk (s * t) g := rfl

@[simp]
theorem height_scale (s : I) (x : Cone G) : height (scale s x) = s * height x := by
  induction x using Quotient.inductionOn with | _ a => rfl

variable [TopologicalSpace G] [TopologicalSpace K]

theorem continuous_mk : Continuous fun a : I × G => mk a.1 a.2 := continuous_quotient_mk'

theorem continuous_height : Continuous (height : Cone G → I) :=
  continuous_fst.quotient_lift _

theorem continuous_map {f : G → K} (hf : Continuous f) : Continuous (map f) :=
  (continuous_fst.prodMk (hf.comp continuous_snd)).quotient_map' _

theorem continuous_scale : Continuous fun p : I × Cone G => scale p.1 p.2 :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := fun p : I × Cone G => scale p.1 p.2)
    (continuous_quotient_mk'.comp
      (((Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))) _)).prodMk
        (continuous_snd.comp continuous_snd)))

end Cone

/-- Milnor's universal space of a group, as a set of sequences of cone points: the heights are
eventually zero and add up to one. It is a topological space, a subspace of the product.


-/
abbrev UniversalSpace (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G] : TopCat :=
  TopCat.of {x : ℕ → Cone G //
    (∃ N, ∀ i ≥ N, Cone.height (x i) = 0) ∧ ∑ᶠ i, (Cone.height (x i) : ℝ) = 1}

namespace UniversalSpace

variable [TopologicalSpace G] [CompactSpace G] [T2Space G] [TopologicalSpace K] [CompactSpace K]
  [T2Space K] [TopologicalSpace L] [CompactSpace L] [T2Space L]

/-- The coordinatewise translation of a sequence of cone points. -/
def translate [Mul G] (g : G) (x : ℕ → Cone G) : ℕ → Cone G := fun i => Cone.map (g * ·) (x i)

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
theorem translate_one [Group G] (x : ℕ → Cone G) : translate 1 x = x := funext fun i => by
  change Cone.map ((1 : G) * ·) (x i) = x i
  induction x i using Quotient.inductionOn with
  | _ a => exact congrArg (Quotient.mk _) (Prod.ext rfl (one_mul a.2))

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
theorem translate_mul [Group G] (g h : G) (x : ℕ → Cone G) :
    translate (g * h) x = translate g (translate h x) := funext fun i => by
  change Cone.map (g * h * ·) (x i) = Cone.map (g * ·) (Cone.map (h * ·) (x i))
  induction x i using Quotient.inductionOn with
  | _ a => exact congrArg (Quotient.mk _) (Prod.ext rfl (mul_assoc g h a.2))

instance [Group G] : MulAction G (UniversalSpace G) where
  smul g x := ⟨translate g x.1, by simpa [translate] using x.2⟩
  one_smul x := Subtype.ext (translate_one x.1)
  mul_smul g h x := Subtype.ext (translate_mul g h x.1)

theorem smul_coe [Group G] (g : G) (x : UniversalSpace G) (i : ℕ) :
    (g • x).1 i = Cone.map (g * ·) (x.1 i) := rfl

instance [Group G] [ContinuousMul G] :
    ContinuousSMul G (UniversalSpace G) where
  continuous_smul := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (isQuotientMap_quotient_mk'.continuous_lift_prod_right
      (g := fun p : G × Cone G => Cone.map (p.1 * ·) p.2)
      (continuous_quotient_mk'.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.mul (continuous_snd.comp continuous_snd))))).comp
      (continuous_fst.prodMk ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))

/-- The vertex of the join at the unit of the zeroth copy of `G`. -/
def point [One G] : UniversalSpace G :=
  ⟨fun i => Cone.mk (if i = 0 then 1 else 0) 1, ⟨1, fun i hi => by
    simp [Nat.one_le_iff_ne_zero.1 hi]⟩, by
    rw [finsum_eq_single _ 0] <;> simp +contextual⟩

/-- The map of universal spaces induced by a map of groups. -/
def map (f : G → K) (x : UniversalSpace G) : UniversalSpace K :=
  ⟨fun i => Cone.map f (x.1 i), by simpa using x.2⟩

theorem continuous_map {f : G → K} (hf : Continuous f) :
    Continuous (map f) :=
  Continuous.subtype_mk (continuous_pi fun i =>
    (Cone.continuous_map hf).comp ((continuous_apply i).comp continuous_subtype_val)) _

theorem map_smul [Group G] [Group K] (f : G →* K) (g : G) (x : UniversalSpace G) :
    map f (g • x) = f g • map f x := by
  refine Subtype.ext (funext fun i => ?_)
  change Cone.map f (Cone.map (g * ·) (x.1 i)) = Cone.map (f g * ·) (Cone.map f (x.1 i))
  induction x.1 i using Quotient.inductionOn with
  | _ a => exact congrArg (Quotient.mk _) (Prod.ext rfl (f.map_mul g a.2))

theorem map_map (f : G → K) (f' : K → L) (x : UniversalSpace G) :
    map f' (map f x) = map (f' ∘ f) x := by
  refine Subtype.ext (funext fun i => ?_)
  change Cone.map f' (Cone.map f (x.1 i)) = Cone.map (f' ∘ f) (x.1 i)
  induction x.1 i using Quotient.inductionOn with | _ a => rfl

end UniversalSpace

end StableHomotopy

end Canon

end
