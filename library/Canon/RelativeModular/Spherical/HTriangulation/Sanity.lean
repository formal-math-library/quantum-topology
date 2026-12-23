/-
Tests of quasi-regular triangulations, H-triangulations, their colourings and numberings.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.SpineCalculus.ColouringClass
import Canon.Lemmas.TuraevViro.DoubleSphere
import Canon.RelativeModular.Spherical.HTriangulation

/-!
# Tests for H-triangulations

* The double of a tetrahedron triangulates the 3-sphere quasi-regularly; with the square
  `0 1 2 3` it is an H-triangulation. It is none of the empty link, nor of the whole sphere, nor
  with all six edges marked.
* A tetrahedron with two of its sides glued to each other, and a triangulation with an ideal
  vertex, are not quasi-regular.
* The coboundaries are colourings and represent the zero class. Eight tetrahedra with four
  vertices have an integral colouring which is no coboundary; over the reals it represents the
  class of the turns along a map to the circle, which the zero colouring does not.
* In a manifold every colouring represents exactly one class. On every H-triangulation every
  class is represented, and by exactly the colourings that differ from one of them by the
  coboundary of a function of the points.
* For every orientation of the sphere the double has a positive numbering; exchanging two
  vertices of a tetrahedron or reversing the orientation spoils it.
-/

noncomputable section

open scoped Manifold

namespace TuraevViro.HTriangulationSanity

variable {M : Type*} [TopologicalSpace M]

/-- The union of the edges `01`, `12`, `23`, `30` of a tetrahedron. -/
def squareLink (T : GluedTetrahedra M) (t : T.Tet) : Set M :=
  ⋃ e ∈ T.cyclicEdges t, T.edgeSet e

/-- The double of a tetrahedron is quasi-regular. -/
theorem doubleSphere_isQuasiRegular : DoubleSphere.triangulation.IsQuasiRegular :=
  ⟨fun _ _ h => h, GluedTetrahedra.injective_pointOf fun _ => rfl⟩

/-- The eight tetrahedra form a quasi-regular triangulation. -/
theorem eight_isQuasiRegular : eightTetrahedra.IsQuasiRegular :=
  ⟨fun _ _ h => h, GluedTetrahedra.injective_pointOf fun _ => rfl⟩

/-- A triangulation with an ideal vertex is not quasi-regular. -/
theorem doubled_ideal_not_isQuasiRegular :
    ¬(doubledTetrahedron fun a => a = 0).IsQuasiRegular :=
  fun h => h.1 false 0 rfl

/-- A tetrahedron with two sides glued to each other is not embedded. -/
theorem rotated_not_isQuasiRegular : ¬rotatedTetrahedron.IsQuasiRegular := by
  intro h
  let x : Fin 4 → truncatedTetrahedron fun _ : Fin 4 => False := fun a =>
    ⟨Pi.single a 1, single_mem_stdSimplex ℝ a, fun _ h => h.elim⟩
  have e : rotatedTetrahedron.tetrahedronMap () (x 1) =
      rotatedTetrahedron.tetrahedronMap () (x 2) :=
    show rotatedTetrahedron.homeo (Quot.mk _ ⟨(), x 1⟩) =
        rotatedTetrahedron.homeo (Quot.mk _ ⟨(), x 2⟩) from
      congrArg _ (Quot.sound ⟨(0 : Fin 2), rfl,
        Pi.single_eq_of_ne (show (0 : Fin 4) ≠ 1 by decide) (1 : ℝ), rfl,
        funext fun b => by
          fin_cases b <;> simp +decide [x, rotatedTetrahedron, Pi.single_apply]⟩)
  have := congrArg (fun p : truncatedTetrahedron fun _ : Fin 4 => False => (p : Fin 4 → ℝ) 1)
    (h.2 () e)
  simp [x] at this

/-- In a quasi-regular triangulation an edge has two distinct ends. -/
theorem vertex_ne {T : GluedTetrahedra M} (h : T.IsQuasiRegular) (t : T.Tet) {a b : Fin 4}
    (hab : a ≠ b) (x y : truncatedTetrahedron (T.ideal t))
    (hx : (x : Fin 4 → ℝ) = Pi.single a 1) (hy : (y : Fin 4 → ℝ) = Pi.single b 1) :
    T.tetrahedronMap t x ≠ T.tetrahedronMap t y := fun e => by
  have := congrArg (fun p : truncatedTetrahedron (T.ideal t) => (p : Fin 4 → ℝ) a) (h.2 t e)
  simp [hx, hy, hab] at this

/-- The double of a tetrahedron as an H-triangulation of the sphere with the square. -/
@[reducible] def doubleH :
    HTriangulation DoubleSphere.Carrier (squareLink DoubleSphere.triangulation false) where
  tri := DoubleSphere.triangulation
  quasiRegular := doubleSphere_isQuasiRegular
  linkEdges := DoubleSphere.triangulation.cyclicEdges false
  two_edges := GluedTetrahedra.ncard_cyclicEdges (T := DoubleSphere.triangulation)
    (fun _ => rfl) false (fun t a x x₀ hx hx₀ => by
    obtain rfl : x = x₀ := Subtype.ext (hx.trans hx₀.symm)
    cases t
    · rfl
    · exact (congrArg _ (Quot.sound ⟨a + 1, rfl,
        by rw [hx]; exact Pi.single_eq_of_ne (by fin_cases a <;> decide) _, rfl, rfl⟩)).symm)
    fun _ _ h => h
  union_edges := rfl

/-- The eight tetrahedra as an H-triangulation. -/
@[reducible] def eightH : HTriangulation EightSpace (squareLink eightTetrahedra (0 : Fin 8)) where
  tri := eightTetrahedra
  quasiRegular := eight_isQuasiRegular
  linkEdges := eightTetrahedra.cyclicEdges (0 : Fin 8)
  two_edges := GluedTetrahedra.ncard_cyclicEdges (T := eightTetrahedra) (fun _ => rfl)
    (0 : Fin 8) eight_vertex_eq
    fun _ _ h => h
  union_edges := rfl

/-- A nonempty space has no H-triangulation of the empty link. -/
theorem isEmpty_hTriangulation_empty [Nonempty M] : IsEmpty (HTriangulation M (∅ : Set M)) :=
  ⟨fun H => by
    obtain ⟨⟨t, x⟩, -⟩ := Quot.exists_rep (H.tri.homeo.symm (Classical.arbitrary M))
    let v : truncatedTetrahedron (H.tri.ideal t) :=
      ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, fun a ha => (H.quasiRegular.1 t a ha).elim⟩
    obtain ⟨e, he, hp⟩ := Set.nonempty_of_ncard_ne_zero
      (by rw [H.two_edges t 0 v rfl]; exact two_ne_zero)
    have : H.tri.tetrahedronMap t v ∈ ⋃ e ∈ H.linkEdges, H.tri.edgeSet e :=
      Set.mem_biUnion he hp
    rw [H.union_edges] at this
    exact this⟩

/-- The vertices of an H-triangulation lie on the link. -/
theorem vertex_mem_link {L : Set M} (H : HTriangulation M L) (t : H.tri.Tet) (a : Fin 4)
    (x : truncatedTetrahedron (H.tri.ideal t)) (hx : (x : Fin 4 → ℝ) = Pi.single a 1) :
    H.tri.tetrahedronMap t x ∈ L := by
  obtain ⟨e, he, hp⟩ := Set.nonempty_of_ncard_ne_zero
    (by rw [H.two_edges t a x hx]; exact two_ne_zero)
  exact (Set.ext_iff.1 H.union_edges _).1 (Set.mem_biUnion he hp)

/-- The double is an H-triangulation of no link filling the sphere. -/
theorem double_not_hTriangulation_univ :
    ¬∃ H : HTriangulation DoubleSphere.Carrier Set.univ, H.tri = DoubleSphere.triangulation := by
  rintro ⟨H, hH⟩
  have hp : DoubleSphere.triangulation.tetrahedronMap false
      ⟨fun _ => 1 / 4, ⟨fun _ => by norm_num, by simp⟩, fun _ h => h.elim⟩ ∈
      ⋃ e : DoubleSphere.triangulation.Edge, DoubleSphere.triangulation.edgeSet e := by
    have h := H.union_edges.ge (Set.mem_univ (DoubleSphere.triangulation.tetrahedronMap false
      ⟨fun _ => 1 / 4, ⟨fun _ => by norm_num, by simp⟩, fun _ h => h.elim⟩))
    obtain ⟨tri, q, link, two, union⟩ := H
    cases hH
    exact Set.iUnion₂_subset_iUnion _ _ h
  obtain ⟨e, u, s, y, -, hy, hp⟩ := Set.mem_iUnion.1 hp
  obtain ⟨a, ha⟩ : ∃ a, a ∉ s.1 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h4 : s.1 = Finset.univ := Finset.eq_univ_of_forall hcon
    simpa [h4] using s.2
  have h := congrFun (GluedTetrahedra.coords_eq_of_pointOf_eq (fun _ => rfl) hp) a
  rw [hy a ha] at h
  norm_num at h

/-- All six edges of the double are no link, since three of them meet at each vertex: in an
H-triangulation of the double some edge is not marked. -/
theorem double_exists_notMem_linkEdges {L : Set DoubleSphere.Carrier}
    (H : HTriangulation DoubleSphere.Carrier L) (hH : H.tri = DoubleSphere.triangulation) :
    ∃ e, e ∉ H.linkEdges := by
  by_contra! hall
  obtain ⟨T, q, E, two, union⟩ := H
  cases hH
  let x : truncatedTetrahedron (DoubleSphere.triangulation.ideal false) :=
    ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, fun _ h => h.elim⟩
  have h := Set.ncard_le_ncard (s := DoubleSphere.triangulation.edge false '' {s | 0 ∈ s.1})
    (t := {e ∈ E | DoubleSphere.triangulation.tetrahedronMap false x ∈
      DoubleSphere.triangulation.edgeSet e}) (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hall _, false, s, x, rfl,
      fun b hb => Pi.single_eq_of_ne (by rintro rfl; exact hb hs) _, rfl⟩) (Set.toFinite _)
  rw [two false 0 x rfl, Set.ncard_image_of_injective _
    fun _ _ h => GluedTetrahedra.tetEdge_eq_of_edge_eq (fun _ => rfl) h,
    Set.ncard_eq_toFinset_card'] at h
  revert h
  decide

/-- The coboundary of a function on the four vertices of the double. -/
def doubleCoboundary {G : Type*} [AddCommGroup G] (f : Fin 4 → G) : doubleH.Colouring G where
  value _ a b := f b - f a
  value_perm _ _ _ _ _ := by rfl
  value_add _ a b c := (sub_add_sub_cancel' _ _ _).symm

/-- The colouring of the eight tetrahedra by the differences of the heights. -/
def eightColouring (G : Type*) [AddCommGroupWithOne G] : eightH.Colouring G where
  value t a b := ((eightHeight t b - eightHeight t a : ℤ) : G)
  value_perm f a b ha hb := by
    have h1 := eightHeight_sub f a ha
    have h2 := eightHeight_sub f b hb
    refine congrArg (Int.cast (R := G)) ?_
    change eightHeight (eightEnd (f, true)) b - eightHeight (eightEnd (f, true)) a =
      eightHeight (eightEnd (f, false)) b - eightHeight (eightEnd (f, false)) a
    omega
  value_add t a b c := by push_cast; abel

/-- The zero colouring of the eight tetrahedra. -/
def eightZero (G : Type*) [AddCommGroup G] : eightH.Colouring G where
  value _ _ _ := 0
  value_perm _ _ _ _ _ := rfl
  value_add _ _ _ _ := (add_zero 0).symm

/-- A colouring is zero on a degenerate edge. -/
theorem value_self {L : Set M} {H : HTriangulation M L} {G : Type*} [AddCommGroup G]
    (Φ : H.Colouring G) (t : H.tri.Tet) (a : Fin 4) : Φ.value t a a = 0 := by
  simpa using Φ.value_add t a a a

/-- A colouring changes its sign with the orientation of an edge. -/
theorem value_swap {L : Set M} {H : HTriangulation M L} {G : Type*} [AddCommGroup G]
    (Φ : H.Colouring G) (t : H.tri.Tet) (a b : Fin 4) : Φ.value t b a = -Φ.value t a b :=
  eq_neg_of_add_eq_zero_left (by rw [← Φ.value_add t b a b, value_self])

/-- The degenerate edges of the double carry zero. -/
theorem doubleColouring_self (Φ : doubleH.Colouring ℤ) : Φ.value false 0 0 = 0 :=
  value_self Φ _ _

/-- No colouring gives `1` to every oriented edge. -/
theorem double_value_ne_one : ¬∃ Φ : doubleH.Colouring ℤ, ∀ t a b, Φ.value t a b = 1 :=
  fun ⟨Φ, h⟩ => one_ne_zero (α := ℤ) ((h false 0 0).symm.trans (doubleColouring_self Φ))

/-- The two tetrahedra of the double are coloured alike. -/
theorem doubleColouring_tet_eq (Φ : doubleH.Colouring ℤ) (a b : Fin 4) :
    Φ.value true a b = Φ.value false a b := by
  obtain ⟨f, hfa, hfb⟩ : ∃ f : Fin 4, a ≠ f ∧ b ≠ f := by revert a b; decide
  exact Φ.value_perm f a b hfa hfb

/-- The colouring of the eight tetrahedra by heights is no coboundary. -/
theorem eightColouring_not_coboundary :
    ¬∃ f : Fin 4 → ℤ, ∀ t a b, (eightColouring ℤ).value t a b = f b - f a := by
  rintro ⟨f, hf⟩
  have h : eightHeight 0 1 - eightHeight 0 0 = eightHeight 4 1 - eightHeight 4 0 :=
    (hf (0 : Fin 8) 0 1).trans (hf (4 : Fin 8) 0 1).symm
  exact absurd h (by decide)

/-- The zero class. -/
def zeroClass (X : Type*) [TopologicalSpace X] (G : Type*) [AddCommGroup G] :
    FirstCohomologyClass X G where
  toFun _ := 0
  homotopic _ := rfl
  trans _ _ := (add_zero 0).symm
  conj _ _ := rfl

/-- A coboundary represents the zero class. -/
theorem doubleCoboundary_represents {G : Type*} [AddCommGroup G] (f : Fin 4 → G) :
    (doubleCoboundary f).Represents (zeroClass DoubleSphere.Carrier G) := by
  classical
  let F : DoubleSphere.Carrier → G := fun p =>
    if h : ∃ a : Fin 4, ∃ (t : Bool) (x : truncatedTetrahedron fun _ : Fin 4 => False),
      (x : Fin 4 → ℝ) = Pi.single a 1 ∧ DoubleSphere.triangulation.pointOf t x = p
    then f h.choose else 0
  refine ⟨fun {x y} _ => F y - F x, fun _ _ _ => rfl,
    fun _ _ => (sub_add_sub_cancel' _ _ _).symm, fun {x} _ => sub_self (F x),
    fun t a b x y γ h => ?_⟩
  have hF : ∀ (s : unitInterval) (c : Fin 4), (1 - (s : ℝ)) • (Pi.single a 1 : Fin 4 → ℝ) +
      (s : ℝ) • Pi.single b 1 = Pi.single c 1 → F (γ s) = f c := by
    intro s c hc
    obtain ⟨p, hp, hγ⟩ := h s
    have hex : ∃ d : Fin 4, ∃ (t : Bool) (x : truncatedTetrahedron fun _ : Fin 4 => False),
        (x : Fin 4 → ℝ) = Pi.single d 1 ∧ DoubleSphere.triangulation.pointOf t x = γ s :=
      ⟨c, t, p, hp.trans hc, hγ⟩
    obtain ⟨u, z, hz, hzp⟩ := hex.choose_spec
    have e := GluedTetrahedra.coords_eq_of_pointOf_eq (T := DoubleSphere.triangulation)
      (fun _ => rfl) (hzp.trans hγ.symm)
    rw [hz, hp, hc] at e
    have hd : hex.choose = c := by
      by_contra hne
      have h1 := congrFun e c
      rw [Pi.single_eq_of_ne (Ne.symm hne), Pi.single_eq_same] at h1
      exact zero_ne_one h1
    simp only [F, dif_pos hex, hd]
  change F y - F x = f b - f a
  have h0 := hF 0 a (by simp)
  have h1 := hF 1 b (by simp)
  rw [γ.source] at h0
  rw [γ.target] at h1
  rw [h0, h1]

/-- The heights represent the turns along the map to the circle. -/
theorem eightColouring_represents :
    (eightColouring ℝ).Represents (Circle.displacementClass eightAngle) :=
  ⟨Circle.displacement eightAngle, fun _ _ => Circle.displacement_homotopic eightAngle,
    Circle.displacement_trans eightAngle, fun _ => rfl, fun t a b x y γ h => by
      change Circle.displacement eightAngle γ = _
      rw [displacement_eightAngle γ h]
      simp [eightColouring]⟩

/-- A function of the paths as in the definition is odd. -/
theorem additive_symm {G : Type*} [AddCommGroup G] (ψ : ∀ {x y : M}, Path x y → G)
    (hh : ∀ {x y : M} (γ γ' : Path x y), γ.Homotopic γ' → ψ γ = ψ γ')
    (ht : ∀ {x y z : M} (γ : Path x y) (γ' : Path y z), ψ (γ.trans γ') = ψ γ + ψ γ')
    {x y : M} (γ : Path x y) : ψ γ.symm = -ψ γ := by
  have h0 : ψ (Path.refl x) = 0 := by
    have h := ht (Path.refl x) (Path.refl x)
    rwa [Path.refl_trans_refl, left_eq_add] at h
  have h1 := hh _ _ (Nonempty.intro (Path.Homotopy.reflTransSymm γ))
  rw [h0, ht] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

/-- Two colourings with one value on an edge of the eight tetrahedra and different values on the
parallel one do not represent the same class. -/
theorem eight_sub_eq {Φ Ψ : eightH.Colouring ℝ} {φ : FirstCohomologyClass EightSpace ℝ}
    (hΦ : Φ.Represents φ) (hΨ : Ψ.Represents φ) :
    Φ.value (0 : Fin 8) 0 1 - Φ.value (4 : Fin 8) 0 1 =
      Ψ.value (0 : Fin 8) 0 1 - Ψ.value (4 : Fin 8) 0 1 := by
  obtain ⟨γ, hγ⟩ := exists_eight_edgePath 0
  obtain ⟨δ, hδ⟩ := exists_eight_edgePath 4
  have key : ∀ Θ : eightH.Colouring ℝ, Θ.Represents φ →
      φ.toFun (γ.trans δ.symm) = Θ.value (0 : Fin 8) 0 1 - Θ.value (4 : Fin 8) 0 1 := by
    rintro Θ ⟨ψ, hh, ht, hl, he⟩
    rw [← hl, ht, additive_symm ψ hh ht, he _ 0 1 γ hγ, he _ 0 1 δ hδ, sub_eq_add_neg]
  rw [← key Φ hΦ, key Ψ hΨ]

/-- The zero colouring does not represent the turns along the map to the circle. -/
theorem eightZero_not_represents :
    ¬(eightZero ℝ).Represents (Circle.displacementClass eightAngle) := fun h => by
  have := eight_sub_eq h eightColouring_represents
  simp [eightColouring, eightZero, eightHeight] at this

/-- The colouring by heights does not represent the zero class. -/
theorem eightColouring_not_represents_zero :
    ¬(eightColouring ℝ).Represents (zeroClass EightSpace ℝ) := fun h => by
  have hz : (eightZero ℝ).Represents (zeroClass EightSpace ℝ) :=
    ⟨fun _ => 0, fun _ _ _ => rfl, fun _ _ => (add_zero 0).symm, fun _ => rfl,
      fun _ _ _ _ _ _ _ => rfl⟩
  have := eight_sub_eq h hz
  simp [eightColouring, eightZero, eightHeight] at this

/-- Every class is represented on every H-triangulation. -/
theorem exists_colouring_represents {L : Set M} (H : HTriangulation M L) {G : Type*}
    [AddCommGroup G] (φ : FirstCohomologyClass M G) : ∃ Φ : H.Colouring G, Φ.Represents φ := by
  obtain ⟨ψ, hψ⟩ := SpineCalculus.PathCocycle.exists_toClass_eq φ
  exact ⟨_, SpineCalculus.cocycleColouring_represents H hψ⟩

/-- On a triangulated manifold every colouring represents exactly one class. -/
theorem existsUnique_represented [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {L : Set M} {H : HTriangulation M L} {G : Type*} [AddCommGroup G] (Φ : H.Colouring G) :
    ∃! φ : FirstCohomologyClass M G, Φ.Represents φ :=
  let ⟨φ, h⟩ := SpineCalculus.exists_represents Φ
  ⟨φ, h, fun _ h' => SpineCalculus.eq_of_represents h' h⟩

/-- The colourings of a class are exactly those that differ from one of them by the coboundary of
a function of the points. -/
theorem represents_iff_coboundary {L : Set M} {H : HTriangulation M L} {G : Type*} [AddCommGroup G]
    {Φ Φ' : H.Colouring G} {φ : FirstCohomologyClass M G} (h : Φ.Represents φ) :
    Φ'.Represents φ ↔ ∃ c : M → G, ∀ t a b, Φ'.value t a b = Φ.value t a b +
      (c (QuantumHyperbolic.corner H.tri H.quasiRegular.1 t b) -
        c (QuantumHyperbolic.corner H.tri H.quasiRegular.1 t a)) := by
  obtain ⟨ψ, rfl, rfl⟩ := SpineCalculus.exists_cocycleColouring_eq h
  constructor
  · intro h'
    obtain ⟨c, rfl⟩ := SpineCalculus.exists_gauge_cocycleColouring_eq h'
    exact ⟨c, fun _ _ _ => rfl⟩
  · rintro ⟨c, hc⟩
    rw [show Φ' = SpineCalculus.cocycleColouring H (ψ.gauge c) from
      SpineCalculus.colouring_ext hc]
    exact SpineCalculus.cocycleColouring_represents H (ψ.toClass_gauge c)

/-- The sphere has an orientation. -/
theorem nonempty_orientation : Nonempty (Manifold.Orientation (𝓡 3) DoubleSphere.Carrier) :=
  Manifold.isOrientable_sphere 3

/-- A numbering is positive exactly for the orientation that it carries to each barycentre. -/
theorem isPositiveNumbering_iff (o : Manifold.Orientation (𝓡 3) DoubleSphere.Carrier)
    (π : DoubleSphere.triangulation.Tet → Equiv.Perm (Fin 4)) :
    DoubleSphere.triangulation.IsPositiveNumbering o π ↔ ∀ t, o.toFun (DoubleSphere.pole t) =
      (DoubleSphere.stdBasis.map (DoubleSphere.linearPart t (π t))).orientation := by
  refine ⟨fun h t => ?_, fun h t => ?_⟩
  · obtain ⟨g, A, hg, ho, hp⟩ := h t
    obtain ⟨-, hloc⟩ := DoubleSphere.exists_localForm t (π t)
    obtain ⟨hc, hA⟩ := hloc g hg
    rw [← (hA A).1 hp, ← hc]
    exact ho
  · obtain ⟨⟨g, hg⟩, hloc⟩ := DoubleSphere.exists_localForm t (π t)
    obtain ⟨hc, hA⟩ := hloc g hg
    refine ⟨g, DoubleSphere.linearPart t (π t), hg, ?_, (hA _).2 rfl⟩
    change o.toFun (g DoubleSphere.centre) = _
    rw [hc]
    exact h t

/-- For every orientation some numbering is positive. -/
theorem exists_isPositiveNumbering (o : Manifold.Orientation (𝓡 3) DoubleSphere.Carrier) :
    ∃ π, DoubleSphere.triangulation.IsPositiveNumbering o π := by
  simp only [isPositiveNumbering_iff]
  suffices h : ∀ t : Bool, ∃ σ, o.toFun (DoubleSphere.pole t) =
      (DoubleSphere.stdBasis.map (DoubleSphere.linearPart t σ)).orientation by
    choose π hπ using h
    exact ⟨π, hπ⟩
  intro t
  rcases Module.Basis.orientation_eq_or_eq_neg
    (DoubleSphere.stdBasis.map (DoubleSphere.linearPart t 1)) (o.toFun (DoubleSphere.pole t))
    with h | h
  · exact ⟨1, h⟩
  · exact ⟨1 * Equiv.swap 2 3, h.trans (DoubleSphere.orientation_linearPart_mul_swap t 1).symm⟩

/-- Exchanging two vertices in every tetrahedron spoils positivity. -/
theorem not_isPositiveNumbering_swap (o : Manifold.Orientation (𝓡 3) DoubleSphere.Carrier)
    (π : DoubleSphere.triangulation.Tet → Equiv.Perm (Fin 4))
    (h : DoubleSphere.triangulation.IsPositiveNumbering o π) :
    ¬DoubleSphere.triangulation.IsPositiveNumbering o fun t => π t * Equiv.swap 2 3 := by
  intro h'
  rw [isPositiveNumbering_iff] at h h'
  have e := (h false).symm.trans (h' false)
  rw [DoubleSphere.orientation_linearPart_mul_swap] at e
  exact Module.Ray.ne_neg_self _ e

/-- A positive numbering is not positive for the opposite orientation. -/
theorem not_isPositiveNumbering_neg (o : Manifold.Orientation (𝓡 3) DoubleSphere.Carrier)
    (π : DoubleSphere.triangulation.Tet → Equiv.Perm (Fin 4))
    (h : DoubleSphere.triangulation.IsPositiveNumbering o π) :
    ¬DoubleSphere.triangulation.IsPositiveNumbering (-o) π := by
  intro h'
  rw [isPositiveNumbering_iff] at h h'
  exact Module.Ray.ne_neg_self _ ((h false).trans (h' false).symm)

end TuraevViro.HTriangulationSanity

end
