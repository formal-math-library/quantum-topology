import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Published3.Seifert.BasedFibreClass
import Canon.Published3.Seifert.FibreClass

/-!
# Tests for the class of the fibre through the base point

* The class is determined up to inversion.
* In the product `B × S¹` the circle `{b} × S¹` gives such a class, it turns once around the circle
  and is trivial in the base; the trivial element is no class of a fibre.
* On a regular fibre of a Seifert fibration, the class of the fibre is represented by a regular
  fibre.
-/

namespace Published3.Seifert.BasedFibreClassTests

open FundamentalGroup

variable {N B : Type*} [TopologicalSpace N] {p : N → B} {x : N} {g g' : FundamentalGroup N x}

/-- The class of a closed curve at its first point represents the curve. -/
theorem representsLoop_cast (γ : C(Circle, N)) (h : x = γ 1) :
    RepresentsLoop (fromPath (.mk ((circleLoop γ).cast h h))) γ := by
  subst h
  exact representsLoop_circleClass γ

/-- Followed backwards, the fibre has the inverse class. -/
theorem isFibreClassAt_inv (h : IsFibreClassAt p g) : IsFibreClassAt p g⁻¹ := by
  obtain ⟨γ, rfl, hγ, hr, rfl⟩ := h
  refine ⟨γ.comp Circle.invMap, by simp [Circle.invMap], ?_, ?_, ?_⟩
  · exact hγ.comp inv_injective
  · rw [← hr]
    exact inv_surjective.range_comp γ
  · refine congrArg (fun q => fromPath (.mk q)) (Path.ext (funext fun t => ?_))
    change γ (Circle.exp (2 * Real.pi * (1 - t))) = γ (Circle.exp (2 * Real.pi * t))⁻¹
    rw [mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]

/-- The class of a fibre is determined up to inversion. -/
theorem eq_or_eq_inv [T2Space N] (h : IsFibreClassAt p g) (h' : IsFibreClassAt p g') :
    g' = g ∨ g' = g⁻¹ := by
  obtain ⟨γ, rfl, hγ, hr, rfl⟩ := h
  obtain ⟨γ', e, hγ', hr', rfl⟩ := h'
  -- the second curve is the first one after a change of the parameter
  have hemb : Topology.IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  have hmem : ∀ z, γ' z ∈ Set.range γ := fun z => (hr.trans hr'.symm) ▸ Set.mem_range_self z
  let s : C(Circle, Circle) := ⟨fun z => hemb.toHomeomorph.symm ⟨γ' z, hmem z⟩,
    hemb.toHomeomorph.symm.continuous.comp (γ'.continuous.subtype_mk hmem)⟩
  have hs : ∀ z, γ (s z) = γ' z := fun z =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨γ' z, hmem z⟩)
  have hs1 : 1 = s 1 := hγ (e.trans (hs 1).symm)
  let c' : FundamentalGroup Circle 1 := fromPath (.mk ((circleLoop s).cast hs1 hs1))
  let c : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have h1 : map γ 1 c' = fromPath (.mk ((circleLoop γ').cast e e)) :=
    congrArg (fun q => fromPath (.mk q)) (Path.ext (funext fun t => hs _))
  have h2 : map γ 1 c = fromPath (.mk ((circleLoop γ).cast rfl rfl)) := rfl
  have h3 := (Circle.representsLoop_iff s c').1 (representsLoop_cast s hs1)
  have h4 : Circle.fundamentalGroupEquiv 1 c = .ofAdd 1 :=
    Circle.fundamentalGroupEquiv_circleClass_id
  have hi : Function.Injective s := fun z w h => hγ' (by rw [← hs z, ← hs w, h])
  rw [← h1, ← h2]
  rcases Circle.degree_eq_one_or_neg_one_of_injective s hi with hd | hd
  · refine .inl (congrArg _ ((Circle.fundamentalGroupEquiv 1).injective ?_))
    rw [h3, h4, hd]
  · refine .inr ((congrArg _ ((Circle.fundamentalGroupEquiv 1).injective ?_)).trans (map_inv _ c))
    rw [h3, map_inv, h4, hd]
    rfl

/-- If the fibre of the base point is the core of a fibred solid torus of multiplicity one in a
Seifert fibration, then its class is represented by a regular fibre. -/
theorem isRegularFibreClass {S : Manifold3.SeifertFibration N} (V : S.FibredTube) (hα : V.α = 1)
    (hc : V.core = {y | S.fibres x y})
    (h : IsFibreClassAt (Quotient.mk S.fibres) g) : IsRegularFibreClass S g := by
  obtain ⟨γ, e, hγ, hr, rfl⟩ := h
  refine ⟨V, γ, hα, hγ, hr.trans (hc.trans ?_).symm, representsLoop_cast γ e⟩
  ext y
  exact ⟨fun h => (Quotient.sound h).symm, fun h => S.fibres.symm (Quotient.exact h)⟩

section Product

variable {B : Type*} [TopologicalSpace B]

/-- The circle `{b} × S¹` in the product of `B` with the circle. -/
def fibre (b : B) : C(Circle, B × Circle) :=
  ⟨fun w => (b, w), by fun_prop⟩

/-- The circle `{b} × S¹` gives a class of the fibre. -/
theorem isFibreClassAt_circleClass (b : B) :
    IsFibreClassAt (Prod.fst : B × Circle → B) (circleClass (fibre b)) := by
  refine ⟨fibre b, rfl, fun w w' h => congrArg Prod.snd h, ?_, rfl⟩
  ext ⟨b', w⟩
  constructor
  · rintro ⟨w', h⟩
    exact (congrArg Prod.fst h).symm
  · rintro (h : b' = b)
    exact ⟨w, Prod.ext h.symm rfl⟩

/-- A class of a fibre of `B × S¹` turns once around the circle and is trivial in the base. -/
theorem winding {x : B × Circle} {g : FundamentalGroup (B × Circle) x}
    (h : IsFibreClassAt Prod.fst g) :
    (Circle.fundamentalGroupEquiv x.2 (map ⟨Prod.snd, continuous_snd⟩ x g) = .ofAdd 1 ∨
      Circle.fundamentalGroupEquiv x.2 (map ⟨Prod.snd, continuous_snd⟩ x g) = .ofAdd (-1)) ∧
    map ⟨Prod.fst, continuous_fst⟩ x g = 1 := by
  obtain ⟨γ, rfl, hγ, hr, rfl⟩ := h
  have hb : ∀ w, (γ w).1 = (γ 1).1 := fun w =>
    show γ w ∈ Prod.fst ⁻¹' {(γ 1).1} from hr ▸ Set.mem_range_self w
  let s : C(Circle, Circle) := (⟨Prod.snd, continuous_snd⟩ : C(B × Circle, Circle)).comp γ
  have hs : Function.Injective s := fun w w' h => hγ (Prod.ext ((hb w).trans (hb w').symm) h)
  have h1 := Circle.fundamentalGroupEquiv_circleClass s
  constructor
  · rcases Circle.degree_eq_one_or_neg_one_of_injective s hs with hd | hd
    · exact .inl (h1.trans (by rw [hd]))
    · exact .inr (h1.trans (by rw [hd]))
  · refine congrArg (fun q => fromPath (.mk q)) (Path.ext (funext fun t => ?_) :
      _ = Path.refl (γ 1).1)
    exact hb _

/-- The trivial element is not a class of a fibre. -/
theorem not_isFibreClassAt_one (x : B × Circle) :
    ¬ IsFibreClassAt Prod.fst (1 : FundamentalGroup (B × Circle) x) := fun h => by
  have := (winding h).1
  rw [map_one, map_one] at this
  revert this
  decide

end Product

end Published3.Seifert.BasedFibreClassTests
