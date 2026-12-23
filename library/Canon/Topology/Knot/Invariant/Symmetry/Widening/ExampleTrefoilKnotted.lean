import Canon.Topology.Knot.Invariant.Symmetry
import Canon.Models.Trefoil.NotIsotopic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.IntermediateValue

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace SymmetryTrefoilKnotted

open Set Function Real

/-- A map of the circle of degree one, in the sense of `Circle.IsDiffeoOfDegree 1`, is onto:
its lift climbs by `2π` over one turn, so it meets every angle (intermediate values).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.1 (unnumbered).
Catalogue: qt-def-knot-as-an-isotopy-equivalence-class. -/
theorem circle_map_surjective {φ : Circle → Circle} (hφ : Circle.IsDiffeoOfDegree 1 φ) :
    Surjective φ := by
  obtain ⟨φ', hc, -, hper, hexp⟩ := hφ
  intro w
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  have hp : (0 : ℝ) < 2 * π := two_pi_pos
  have hmem := toIcoMod_mem_Ico hp (φ' 0) s
  have h2 : φ' (2 * π) = φ' 0 + 2 * π := by simpa using hper 0
  obtain ⟨t, -, ht⟩ : toIcoMod hp (φ' 0) s ∈ φ' '' Icc 0 (2 * π) :=
    intermediate_value_Icc hp.le hc.continuous.continuousOn
      ⟨hmem.1, by rw [h2]; exact hmem.2.le⟩
  refine ⟨Circle.exp t, ?_⟩
  rw [hexp, ht, Circle.exp_eq_exp]
  refine ⟨-toIcoDiv hp (φ' 0) s, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  push_cast
  ring

/-- An orientation-preserving reparametrization does not change the image of a knot.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.1 (unnumbered).
Catalogue: qt-def-knot-as-an-isotopy-equivalence-class. -/
theorem range_eq_of_reparam {f g : ParametrizedKnot} (h : ParametrizedKnot.Reparam 1 f g) :
    range ⇑g = range ⇑f := by
  obtain ⟨φ, hφ, e⟩ := h
  rw [e, range_comp, (circle_map_surjective hφ).range_eq, image_univ]

/-- If a homeomorphism of `ℝ³` carries the image of `f` onto that of `g`, its inverse carries the
image of `g` onto that of `f`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2.
Catalogue: qt-def-ambient-equivalence-of-embeddings. -/
theorem image_symm {f g : Circle → ℝ³} (h : ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range f = range g) :
    ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range g = range f := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨ψ.symm, by rw [← hψ, image_image]; simp⟩

/-- Homeomorphisms of `ℝ³` carrying the image of `f` onto that of `g`, and that of `g` onto that
of `k`, compose to one carrying the image of `f` onto that of `k`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.2.
Catalogue: qt-def-ambient-equivalence-of-embeddings. -/
theorem image_trans {f g k : Circle → ℝ³} (h₁ : ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range f = range g)
    (h₂ : ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range g = range k) :
    ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range f = range k := by
  obtain ⟨ψ₁, hψ₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂⟩ := h₂
  exact ⟨ψ₁.trans ψ₂, by rw [← hψ₂, ← hψ₁, image_image]; rfl⟩

/-- An isotopy of parametrized knots is an isotopy of the bare maps of the models file.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 1.2.2.
Catalogue: qt-def-isotopy-equivalence-relation-on-knots. -/
theorem rawIsotopic_of_isotopic {f g : ParametrizedKnot} (h : f.Isotopic g) :
    TrefoilR3.RawIsotopic ⇑f ⇑g := by
  obtain ⟨H, b, hb, hg⟩ := h
  unfold TrefoilR3.RawIsotopic TrefoilR3.IsRawKnot TrefoilR3.IsRawFamily
  refine ⟨H.interval, fun u => ⇑(H.knot u), fun u => ?_, H.isSmoothFamily,
    ⟨H.base, H.base_mem, congrArg DFunLike.coe H.knot_base⟩, ⟨b, hb, congrArg DFunLike.coe hg⟩⟩
  exact ⟨(H.knot u).injective', (H.knot u).contDiff', (H.knot u).deriv_ne_zero'⟩

/-- Isotopic knots have images carried onto one another by a homeomorphism of `ℝ³`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 1.2.2.
Catalogue: qt-def-isotopy-equivalence-relation-on-knots. -/
theorem image_of_isotopic {f g : ParametrizedKnot} (h : f.Isotopic g) :
    ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range ⇑f = range ⇑g := by
  obtain ⟨ψ, hψ⟩ := TrefoilR3.Join.exists_homeomorph_of_rawIsotopic (rawIsotopic_of_isotopic h)
  exact ⟨ψ, by rw [← range_comp]; exact congrArg range (funext hψ)⟩

/-- Parametrized knots of the same oriented knot have images carried onto one another by a
homeomorphism of `ℝ³` (the identity: the image is the same).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.1 (unnumbered).
Catalogue: qt-def-knot-as-an-isotopy-equivalence-class. -/
theorem image_of_orientedKnot_eq {f g : ParametrizedKnot}
    (h : (Quot.mk (ParametrizedKnot.Reparam 1) f : OrientedKnot) = Quot.mk _ g) :
    ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range ⇑f = range ⇑g := by
  have hg := Quot.eqvGen_exact h
  clear h
  induction hg with
  | rel f g hr => exact ⟨Homeomorph.refl _, by rw [range_eq_of_reparam hr]; simp⟩
  | refl f => exact ⟨Homeomorph.refl _, by simp⟩
  | symm f g _ ih => exact image_symm ih
  | trans f g k _ _ ih₁ ih₂ => exact image_trans ih₁ ih₂

/-- Parametrized knots of the same knot type have images carried onto one another by a
homeomorphism of `ℝ³`: that relation is an equivalence and contains isotopy and
orientation-preserving reparametrization, of which `KnotType` is the quotient.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants,
§1.5.1.
Catalogue: qt-con-connected-sum-of-knots. -/
theorem image_of_mk_eq {f g : ParametrizedKnot} (h : KnotType.mk f = KnotType.mk g) :
    ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range ⇑f = range ⇑g := by
  have key : ∀ K L : OrientedKnot, Relation.EqvGen OrientedKnot.Isotopic K L →
      ∀ f g : ParametrizedKnot, Quot.mk _ f = K → Quot.mk _ g = L →
        ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range ⇑f = range ⇑g := by
    intro K L hKL
    induction hKL with
    | rel K L hr =>
      intro f g hf hg
      obtain ⟨f', g', hf', hg', hi⟩ := hr
      exact image_trans (image_of_orientedKnot_eq (hf.trans hf'.symm))
        (image_trans (image_of_isotopic hi) (image_of_orientedKnot_eq (hg'.trans hg.symm)))
    | refl K =>
      intro f g hf hg
      exact image_of_orientedKnot_eq (hf.trans hg.symm)
    | symm K L _ ih =>
      intro f g hf hg
      exact image_symm (ih g f hg hf)
    | trans K L M _ _ ih₁ ih₂ =>
      intro f g hf hg
      obtain ⟨l, hl⟩ := Quot.exists_rep L
      exact image_trans (ih₁ f l hf hl) (ih₂ l g hl hg)
  have h' : Quot.mk OrientedKnot.Isotopic (Quot.mk (ParametrizedKnot.Reparam 1) f) =
      Quot.mk OrientedKnot.Isotopic (Quot.mk (ParametrizedKnot.Reparam 1) g) := h
  exact key _ _ (Quot.eqvGen_exact h') f g rfl rfl

/-- No homeomorphism of `ℝ³` carries the image of the smooth trefoil onto the plane circle.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Example 1.1.3.
Catalogue: qt-def-trefoil-knot. -/
theorem not_image_trefoil_circle : ¬ ∃ ψ : ℝ³ ≃ₜ ℝ³,
    ψ '' range ⇑ParametrizedKnot.trefoil = range ⇑ParametrizedKnot.standardCircle := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨Ψ, hΨ⟩ := TrefoilR3.SphereExtend.extend_sphere ψ
  have e2 : ψ '' range TrefoilR3.trefoilR3 = range TrefoilR3.circleR3 := hψ
  have hE : ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' range (fun z => TrefoilR3.sig (TrefoilR3.trefoilR3 z))
      = range TrefoilKnotTube.greatCircle := by
    refine ⟨Ψ, ?_⟩
    rw [← range_comp]
    have e1 : (⇑Ψ ∘ fun z => TrefoilR3.sig (TrefoilR3.trefoilR3 z)) =
        TrefoilR3.sig ∘ (⇑ψ ∘ TrefoilR3.trefoilR3) := funext fun z => hΨ _
    rw [e1, range_comp, range_comp, e2, ← range_comp]
    exact congrArg range (funext TrefoilR3.sig_circle)
  exact TrefoilComplement.Join.not_exists_homeomorph
    (TrefoilR3.coarseEquivalent_trans (TrefoilR3.coarseEquivalent_symm TrefoilR3.Join.sig_trefoil)
      hE)

/-- The knot type of the smooth trefoil is not the unknot: the trefoil is knotted, also up to
the equivalence closure of isotopy and reparametrization.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants,
Example 1.1.3 (the curve).
Catalogue: qt-def-trefoil-knot. -/
theorem trefoil_ne_unknot : KnotType.mk ParametrizedKnot.trefoil ≠ KnotType.unknot :=
  fun h => not_image_trefoil_circle (image_of_mk_eq (g := ParametrizedKnot.standardCircle) h)

end SymmetryTrefoilKnotted
