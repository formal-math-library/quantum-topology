import Canon.Topology.Knot.Invariant.Symmetry.KnotGroup
import Canon.Diagram.FoxColouring.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Knot.ConnectedSum.Witnesses.TrefoilSums
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CircleMap
import Canon.Lemmas.Knot.HomCountColourings
import Canon.Lemmas.Knot.SumHomCount
import Canon.Lemmas.Knot.UnknotGroup

/-!
# Tests for the knot group

The complement of the standard circle contains the origin and none of the points of the circle;
the group of the standard circle, the trivial knot, is infinite cyclic at every base point, so it
is infinite and commutative; the group of a knot depends only on the image of the knot, and does
not change when the base point moves along a path.

The complement of a knot is path-connected, so the group is the same at all base points, and
isotopic knots have isomorphic groups. The abelianised group of a knot is cyclic, but the group
itself is finer: the group of the trefoil has twelve homomorphisms to the symmetric group on
three letters and is not commutative, the group of the figure-eight knot has six of them and
thirty homomorphisms to the dihedral group of order ten, and the group of the trivial knot has
six and ten. The three groups are pairwise not isomorphic.
-/

namespace ParametrizedKnot

open Set

section Complement

/-- A point lies in the complement of a knot exactly when the knot does not pass through it. -/
theorem mem_complement_iff (k : ParametrizedKnot) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ k.complement ↔ ∀ z, k z ≠ p := by
  simp [complement]

/-- No point of a knot lies in its complement. -/
theorem apply_notMem_complement (k : ParametrizedKnot) (z : Circle) : k z ∉ k.complement :=
  fun h => h ⟨z, rfl⟩

/-- The centre of the standard circle lies in its complement. -/
theorem zero_mem_complement_standardCircle :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardCircle.complement := by
  rintro ⟨z, hz⟩
  have h0 : (z : ℂ).re = 0 := congrArg (· 0) hz
  have h1 : (z : ℂ).im = 0 := congrArg (· 1) hz
  exact Circle.coe_ne_zero z (Complex.ext h0 h1)

/-- The point `(1, 0, 0)` of the standard circle is not in its complement. -/
theorem notMem_complement_standardCircle : !₂[(1 : ℝ), 0, 0] ∉ standardCircle.complement := by
  intro h
  refine h ⟨1, ?_⟩
  show !₂[((1 : Circle) : ℂ).re, ((1 : Circle) : ℂ).im, 0] = _
  simp

/-- The image of the standard circle is the image of the unknot `t ↦ (cos t, sin t, 0)` of
`Knot.unknot`. -/
theorem range_standardCircle : range standardCircle = range (Knot.unknot 0) := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine ⟨t, ?_⟩
    show !₂[Real.cos t, Real.sin t, 0] =
      !₂[((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im, 0]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rintro ⟨t, rfl⟩
    refine ⟨Circle.exp t, ?_⟩
    show !₂[((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im, 0] =
      !₂[Real.cos t, Real.sin t, 0]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The origin is not on the trefoil `z ↦ ((2 + re z³) re z², (2 + re z³) im z², im z³)`: it
lies in the complement. -/
theorem zero_mem_complement_trefoil : (0 : EuclideanSpace ℝ (Fin 3)) ∈ trefoil.complement := by
  rintro ⟨z, hz⟩
  have h0 : (2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).re = 0 := congrArg (· 0) hz
  have h1 : (2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).im = 0 := congrArg (· 1) hz
  have hpos : 0 < 2 + ((z ^ 3 : Circle) : ℂ).re := by
    have h := Complex.abs_re_le_norm ((z ^ 3 : Circle) : ℂ)
    rw [Circle.norm_coe] at h
    linarith [neg_abs_le ((z ^ 3 : Circle) : ℂ).re]
  exact Circle.coe_ne_zero (z ^ 2) (Complex.ext
    ((mul_eq_zero.1 h0).resolve_left hpos.ne') ((mul_eq_zero.1 h1).resolve_left hpos.ne'))

/-- The image of a knot is the image of its periodic curve `t ↦ k (e^{it})`. -/
theorem range_toLink (k : ParametrizedKnot) : range (k.toLink 0) = range k := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp t, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t, rfl⟩

/-- The complement of a knot is path-connected. -/
theorem pathConnectedSpace_complement (k : ParametrizedKnot) :
    PathConnectedSpace k.complement := by
  have h := Knot.pathConnectedSpace_compl_range k.toLink
  rwa [range_toLink] at h

end Complement

section Group

/-- The group of the trivial knot is infinite cyclic: at every base point, the knot group of the
standard circle is isomorphic to `ℤ`. -/
theorem knotGroup_standardCircle (x : standardCircle.complement) :
    Nonempty (standardCircle.knotGroup x ≃* Multiplicative ℤ) := by
  have := Knot.Link.pathConnectedSpace_complement_knot Knot.unknot.toSphere
  obtain ⟨y⟩ : Nonempty ↥Knot.unknot.toSphere.complement := inferInstance
  let e : ↥standardCircle.complement ≃ₜ ↥(range (Knot.unknot 0))ᶜ :=
    Homeomorph.setCongr (congrArg compl range_standardCircle)
  obtain ⟨f⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_toSphere Knot.unknot (e x) y
  exact ⟨((FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans f.symm).trans
    (Knot.unknotGroupEquiv y)⟩

/-- The centre of the standard circle is a base point of its complement, and the group of the
trivial knot at the centre is infinite cyclic. -/
theorem knotGroup_standardCircle_zero :
    ∃ x : standardCircle.complement, (x : EuclideanSpace ℝ (Fin 3)) = 0 ∧
      Nonempty (standardCircle.knotGroup x ≃* Multiplicative ℤ) :=
  ⟨⟨0, zero_mem_complement_standardCircle⟩, rfl, knotGroup_standardCircle _⟩

/-- The group of the trivial knot is infinite, so it is not the group of a point. -/
theorem infinite_knotGroup_standardCircle (x : standardCircle.complement) :
    Infinite (standardCircle.knotGroup x) := by
  obtain ⟨e⟩ := knotGroup_standardCircle x
  exact Infinite.of_injective e.symm e.symm.injective

/-- The group of the trivial knot is commutative. -/
theorem knotGroup_standardCircle_mul_comm (x : standardCircle.complement)
    (a b : standardCircle.knotGroup x) : a * b = b * a := by
  obtain ⟨e⟩ := knotGroup_standardCircle x
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

/-- The knot group sees a knot only through its image: knots with the same image have isomorphic
groups at the same base point. -/
theorem knotGroup_congr_range (k k' : ParametrizedKnot) (h : range k = range k')
    (x : k.complement) (x' : k'.complement) (hx : (x : EuclideanSpace ℝ (Fin 3)) = x') :
    Nonempty (k.knotGroup x ≃* k'.knotGroup x') := by
  obtain rfl : Homeomorph.setCongr (congrArg compl h) x = x' := Subtype.ext hx
  exact ⟨FundamentalGroup.mulEquivOfHomotopyEquiv
    (Homeomorph.setCongr (congrArg compl h) : ↥k.complement ≃ₜ ↥k'.complement).toHomotopyEquiv x⟩

/-- Moving the base point along a path in the complement does not change the knot group up to
isomorphism. -/
theorem knotGroup_congr_joined (k : ParametrizedKnot) (x y : k.complement) (h : Joined x y) :
    Nonempty (k.knotGroup x ≃* k.knotGroup y) :=
  ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath h.somePath⟩

/-- The knot group is the same at all base points, up to isomorphism: the complement of a knot is
path-connected. -/
theorem knotGroup_congr_basePoint (k : ParametrizedKnot) (x y : k.complement) :
    Nonempty (k.knotGroup x ≃* k.knotGroup y) :=
  have := k.pathConnectedSpace_complement
  knotGroup_congr_joined k x y (PathConnectedSpace.joined x y)

/-- **The knot group is an invariant of knots**: isotopic knots have isomorphic groups, at all
base points. -/
theorem knotGroup_congr_isotopic {k k' : ParametrizedKnot} (h : k.Isotopic k')
    (x : k.complement) (x' : k'.complement) : Nonempty (k.knotGroup x ≃* k'.knotGroup x') := by
  have hc : k.complement = k.toLink.carrierᶜ := by
    rw [Knot.carrier_eq_range_of_knot, range_toLink]
    rfl
  have hc' : k'.complement = (range (k'.toLink 0))ᶜ := by
    rw [range_toLink]
    rfl
  let e : ↥k.complement ≃ₜ ↥(k.toLink.carrierᶜ) := Homeomorph.setCongr hc
  let e' : ↥k'.complement ≃ₜ ↥(range (k'.toLink 0))ᶜ := Homeomorph.setCongr hc'
  obtain ⟨f⟩ := (toLink_isotopicB_iff.2 h).nonempty_mulEquiv_fundamentalGroup_compl_range
    (e x) (e' x')
  exact ⟨((FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans f).trans
    (FundamentalGroup.mulEquivOfHomotopyEquiv e'.toHomotopyEquiv x').symm⟩

/-- The abelianised group of a knot is cyclic, at every base point. -/
theorem isCyclic_abelianization_knotGroup (k : ParametrizedKnot) (x : k.complement) :
    IsCyclic (Abelianization (k.knotGroup x)) := by
  have hc : k.complement = (range (k.toLink 0))ᶜ := by
    rw [range_toLink]
    rfl
  let e : ↥k.complement ≃ₜ ↥(range (k.toLink 0))ᶜ := Homeomorph.setCongr hc
  have hcyc := Knot.isCyclic_abelianization_fundamentalGroup_compl_range k.toLink (e x)
  let f : FundamentalGroup ↥(range (k.toLink 0))ᶜ (e x) ≃* k.knotGroup x :=
    (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).symm
  exact isCyclic_of_surjective f.abelianizationCongr f.abelianizationCongr.surjective

end Group

section Count

open scoped Manifold

/-- The homomorphisms from the group of a knot, given as the map of the circle of a periodic
curve `K`, to a group `G` are as many as the count `h_G(K)` of `Knot.Link.homCount`, taken at
any base point. -/
theorem card_monoidHom_knotGroup_toParametrizedKnot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (x : K.toParametrizedKnot.complement) (y : ↥(K.carrierᶜ)) (G : Type*) [Group G] :
    Nat.card (K.toParametrizedKnot.knotGroup x →* G) = K.homCount y G := by
  have hc : K.toParametrizedKnot.complement = (range (K 0))ᶜ := by
    rw [← Knot.Link.toParametrizedKnot_toLink K, range_toLink,
      Knot.Link.toParametrizedKnot_toLink K]
    rfl
  let e : ↥K.toParametrizedKnot.complement ≃ₜ ↥(range (K 0))ᶜ := Homeomorph.setCongr hc
  rw [(Knot.Link.IsotopicB.refl K).homCount_eq_card_compl_range y (e x)]
  exact Nat.card_congr
    (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).monoidHomCongrLeftEquiv

/-- The group of the trivial knot has as many homomorphisms to a group `G` as `G` has elements:
a homomorphism is given by the image of a generator. -/
theorem card_monoidHom_knotGroup_standardCircle (x : standardCircle.complement) (G : Type*)
    [Group G] : Nat.card (standardCircle.knotGroup x →* G) = Nat.card G := by
  obtain ⟨e⟩ := knotGroup_standardCircle x
  exact Nat.card_congr (e.monoidHomCongrLeftEquiv.trans (zpowersHom G).symm)

/-- **The group of the trefoil** has twelve homomorphisms to the symmetric group on three
letters: six through the integers and six onto the symmetric group. -/
theorem card_monoidHom_knotGroup_trefoil (x : trefoil.complement) :
    Nat.card (trefoil.knotGroup x →* Equiv.Perm (Fin 3)) = 12 := by
  revert x
  rw [← Knot.toParametrizedKnot_leftTrefoil]
  intro x
  have := Knot.pathConnectedSpace_compl_carrier Knot.leftTrefoil
  obtain ⟨y⟩ : Nonempty ↥(Knot.leftTrefoil.carrierᶜ) := inferInstance
  rw [card_monoidHom_knotGroup_toParametrizedKnot _ x y, Knot.homCount_perm_three_leftTrefoil]

/-- **The group of the figure-eight knot** has thirty homomorphisms to the dihedral group of
order ten: ten through the integers and twenty onto the dihedral group. -/
theorem card_monoidHom_knotGroup_figureEight
    (x : Knot.figureEight.toParametrizedKnot.complement) :
    Nat.card (Knot.figureEight.toParametrizedKnot.knotGroup x →* DihedralGroup 5) = 30 := by
  have := Knot.pathConnectedSpace_compl_carrier Knot.figureEight
  obtain ⟨y⟩ : Nonempty ↥(Knot.figureEight.carrierᶜ) := inferInstance
  have := Knot.Link.pathConnectedSpace_complement_knot Knot.figureEight.toSphere
  obtain ⟨z⟩ : Nonempty ↥Knot.figureEight.toSphere.complement := inferInstance
  rw [card_monoidHom_knotGroup_toParametrizedKnot _ x y,
    ← Knot.Link.homCount_toSphere Knot.figureEight y z, Knot.Link.homCount_dihedralGroup 5 _ z
      Diagram.PD.PresentsSanity.isDiagramOfSphere_figureEight.1,
    Diagram.PD.numFoxColourings_figureEight_five]

/-- The group of the figure-eight knot has six homomorphisms to the symmetric group on three
letters, all of them through the integers. -/
theorem card_monoidHom_knotGroup_figureEight_perm
    (x : Knot.figureEight.toParametrizedKnot.complement) :
    Nat.card (Knot.figureEight.toParametrizedKnot.knotGroup x →* Equiv.Perm (Fin 3)) = 6 := by
  have := Knot.pathConnectedSpace_compl_carrier Knot.figureEight
  obtain ⟨y⟩ : Nonempty ↥(Knot.figureEight.carrierᶜ) := inferInstance
  have := Knot.Link.pathConnectedSpace_complement_knot Knot.figureEight.toSphere
  obtain ⟨z⟩ : Nonempty ↥Knot.figureEight.toSphere.complement := inferInstance
  rw [card_monoidHom_knotGroup_toParametrizedKnot _ x y,
    ← Knot.Link.homCount_toSphere Knot.figureEight y z, Knot.Link.homCount_perm_three _ z
      Diagram.PD.PresentsSanity.isDiagramOfSphere_figureEight.1,
    Diagram.PD.numFoxColourings_figureEight_three]

/-- A knot whose group is commutative has at most as many homomorphisms from its group to a
finite group `G` as `G` has elements: the group is then cyclic, as its abelianised group is, and
a homomorphism is given by the image of a generator. -/
theorem card_monoidHom_knotGroup_le_of_mul_comm (k : ParametrizedKnot) (x : k.complement)
    (hcomm : ∀ a b : k.knotGroup x, a * b = b * a) (G : Type*) [Group G] [Finite G] :
    Nat.card (k.knotGroup x →* G) ≤ Nat.card G := by
  have hbot : commutator (k.knotGroup x) = ⊥ :=
    (commutator_eq_bot_iff_center_eq_top _).2 ((Subgroup.eq_top_iff' _).2 fun a =>
      Subgroup.mem_center_iff.2 fun b => hcomm b a)
  have hinj : Function.Injective (Abelianization.of (G := k.knotGroup x)) := by
    rw [← MonoidHom.ker_eq_bot_iff, Abelianization.ker_of, hbot]
  have := isCyclic_abelianization_knotGroup k x
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Abelianization (k.knotGroup x))
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  have hγ : ∀ a : k.knotGroup x, ∃ n : ℤ, γ ^ n = a := fun a => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (Abelianization.of a))
    exact ⟨n, hinj (by rw [map_zpow]; exact hn)⟩
  refine Nat.card_le_card_of_injective (fun φ => φ γ) fun φ ψ h => MonoidHom.ext fun a => ?_
  obtain ⟨n, rfl⟩ := hγ a
  rw [map_zpow, map_zpow]
  exact congrArg (· ^ n) h

/-- **The group of the trefoil is not commutative.** -/
theorem exists_mul_ne_mul_knotGroup_trefoil (x : trefoil.complement) :
    ∃ a b : trefoil.knotGroup x, a * b ≠ b * a := by
  by_contra hcomm
  push Not at hcomm
  have hle := card_monoidHom_knotGroup_le_of_mul_comm trefoil x hcomm (Equiv.Perm (Fin 3))
  rw [card_monoidHom_knotGroup_trefoil, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin] at hle
  exact absurd hle (by decide)

/-- **The group of the figure-eight knot is not commutative.** -/
theorem exists_mul_ne_mul_knotGroup_figureEight
    (x : Knot.figureEight.toParametrizedKnot.complement) :
    ∃ a b : Knot.figureEight.toParametrizedKnot.knotGroup x, a * b ≠ b * a := by
  by_contra hcomm
  push Not at hcomm
  have hle := card_monoidHom_knotGroup_le_of_mul_comm _ x hcomm (DihedralGroup 5)
  rw [card_monoidHom_knotGroup_figureEight, DihedralGroup.nat_card] at hle
  exact absurd hle (by decide)

/-- The group of the trefoil is not the group of the trivial knot: it is not infinite cyclic. -/
theorem not_nonempty_mulEquiv_knotGroup_trefoil_standardCircle (x : trefoil.complement)
    (y : standardCircle.complement) :
    ¬ Nonempty (trefoil.knotGroup x ≃* standardCircle.knotGroup y) := by
  rintro ⟨e⟩
  have h : Nat.card (trefoil.knotGroup x →* Equiv.Perm (Fin 3)) =
      Nat.card (standardCircle.knotGroup y →* Equiv.Perm (Fin 3)) :=
    Nat.card_congr e.monoidHomCongrLeftEquiv
  rw [card_monoidHom_knotGroup_trefoil, card_monoidHom_knotGroup_standardCircle,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
  exact absurd h (by decide)

/-- The group of the figure-eight knot is not the group of the trivial knot. -/
theorem not_nonempty_mulEquiv_knotGroup_figureEight_standardCircle
    (x : Knot.figureEight.toParametrizedKnot.complement) (y : standardCircle.complement) :
    ¬ Nonempty (Knot.figureEight.toParametrizedKnot.knotGroup x ≃*
      standardCircle.knotGroup y) := by
  rintro ⟨e⟩
  have h : Nat.card (Knot.figureEight.toParametrizedKnot.knotGroup x →* DihedralGroup 5) =
      Nat.card (standardCircle.knotGroup y →* DihedralGroup 5) :=
    Nat.card_congr e.monoidHomCongrLeftEquiv
  rw [card_monoidHom_knotGroup_figureEight, card_monoidHom_knotGroup_standardCircle,
    DihedralGroup.nat_card] at h
  exact absurd h (by decide)

/-- The group of the trefoil is not the group of the figure-eight knot. -/
theorem not_nonempty_mulEquiv_knotGroup_trefoil_figureEight (x : trefoil.complement)
    (y : Knot.figureEight.toParametrizedKnot.complement) :
    ¬ Nonempty (trefoil.knotGroup x ≃* Knot.figureEight.toParametrizedKnot.knotGroup y) := by
  rintro ⟨e⟩
  have h : Nat.card (trefoil.knotGroup x →* Equiv.Perm (Fin 3)) =
      Nat.card (Knot.figureEight.toParametrizedKnot.knotGroup y →* Equiv.Perm (Fin 3)) :=
    Nat.card_congr e.monoidHomCongrLeftEquiv
  rw [card_monoidHom_knotGroup_trefoil, card_monoidHom_knotGroup_figureEight_perm] at h
  exact absurd h (by decide)

/-- The knot group tells the trefoil from the trivial knot: the two are not isotopic, since their
groups are not isomorphic. -/
theorem not_isotopic_trefoil_standardCircle : ¬ trefoil.Isotopic standardCircle := fun h =>
  not_nonempty_mulEquiv_knotGroup_trefoil_standardCircle ⟨0, zero_mem_complement_trefoil⟩
    ⟨0, zero_mem_complement_standardCircle⟩ (knotGroup_congr_isotopic h _ _)

end Count

end ParametrizedKnot
