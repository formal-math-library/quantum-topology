import Canon.Topology.Knot.Khovanov.Lee
import Canon.Lemmas.Khovanov.OneCrossingCube

/-!
# The cubes of the two diagrams of the unknot with one crossing

Models for the tests of Lee's cubes:

* the curl (`curlRes`, `curlCube`, `curlLee`): two circles at the `0`-smoothing merge into one
  circle at the `1`-smoothing, so that the complex is `V ⊗ V → V`;
* the kink (`kinkRes`, `kinkCube`, `kinkLee`): the same two pictures in the other order, one
  circle splitting into two, so that the complex is `V → V ⊗ V`.

The circles are spheres of the plane `ℝ × ℝ`, which for its norm are boundaries of squares.
-/

namespace Khovanov.Lee.Sanity

open scoped TensorProduct

section Curl

/-- The two resolutions of a diagram of the unknot with one crossing `()`, drawn with spheres of
the plane `ℝ × ℝ` (for its norm these are boundaries of squares): two circles side by side at the
`0`-smoothing, one circle around both at the `1`-smoothing. The points `(-3, 0)` and `(3, 0)` lie
on every resolution. -/
def curlRes (J : Unit → Bool) : Set (ℝ × ℝ) :=
  if J () = true then Metric.sphere 0 3 else Metric.sphere (-2, 0) 1 ∪ Metric.sphere (2, 0) 1

/-- The point `(-3, 0)` lies on the left circle of the `0`-smoothing. -/
theorem left_mem_sphere : ((-3 : ℝ), (0 : ℝ)) ∈ Metric.sphere ((-2 : ℝ), (0 : ℝ)) 1 := by
  simp
  norm_num

/-- The point `(3, 0)` lies on the right circle of the `0`-smoothing. -/
theorem right_mem_sphere : ((3 : ℝ), (0 : ℝ)) ∈ Metric.sphere ((2 : ℝ), (0 : ℝ)) 1 := by
  simp
  norm_num

/-- The point `(-3, 0)` lies on both resolutions. -/
theorem left_mem_curlRes (J : Unit → Bool) : ((-3 : ℝ), (0 : ℝ)) ∈ curlRes J := by
  rw [curlRes]
  split_ifs
  · simp [Prod.norm_def]
  · exact Or.inl left_mem_sphere

/-- The point `(3, 0)` lies on both resolutions. -/
theorem right_mem_curlRes (J : Unit → Bool) : ((3 : ℝ), (0 : ℝ)) ∈ curlRes J := by
  rw [curlRes]
  split_ifs
  · simp [Prod.norm_def]
  · exact Or.inr right_mem_sphere

/-- The circle through `(-3, 0)` of the resolution at `J`. -/
def leftCircle (J : Unit → Bool) : ConnectedComponents (curlRes J) :=
  ConnectedComponents.mk ⟨(-3, 0), left_mem_curlRes J⟩

/-- The circle through `(3, 0)` of the resolution at `J`. -/
def rightCircle (J : Unit → Bool) : ConnectedComponents (curlRes J) :=
  ConnectedComponents.mk ⟨(3, 0), right_mem_curlRes J⟩

/-- The `1`-smoothing is one circle. -/
theorem eq_leftCircle {J : Unit → Bool} (h : J () = true) (c : ConnectedComponents (curlRes J)) :
    c = leftCircle J := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  have hS : curlRes J = Metric.sphere 0 3 := if_pos h
  exact mk_eq_mk_of_isPreconnected (A := curlRes J)
    (hS ▸ (isConnected_sphere_plane 0 (by norm_num)).isPreconnected) subset_rfl p.2
    (left_mem_curlRes J)

/-- The `0`-smoothing is the union of the two small circles. -/
theorem curlRes_of_false {J : Unit → Bool} (h : J () = false) :
    curlRes J = Metric.sphere (-2, 0) 1 ∪ Metric.sphere (2, 0) 1 :=
  if_neg (by simp [h])

/-- The `0`-smoothing is two circles: every component is the left or the right one. -/
theorem eq_leftCircle_or_eq_rightCircle {J : Unit → Bool} (h : J () = false)
    (c : ConnectedComponents (curlRes J)) : c = leftCircle J ∨ c = rightCircle J := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  have hS := curlRes_of_false h
  rcases hS.subset p.2 with hp | hp
  · exact Or.inl (mk_eq_mk_of_isPreconnected
      (isConnected_sphere_plane _ zero_le_one).isPreconnected
      (hS ▸ Set.subset_union_left) hp left_mem_sphere)
  · exact Or.inr (mk_eq_mk_of_isPreconnected
      (isConnected_sphere_plane _ zero_le_one).isPreconnected
      (hS ▸ Set.subset_union_right) hp right_mem_sphere)

/-- The two circles of the `0`-smoothing are different. -/
theorem leftCircle_ne_rightCircle {J : Unit → Bool} (h : J () = false) :
    leftCircle J ≠ rightCircle J := by
  refine mk_ne_mk_of_isClosed (A := Metric.sphere (-2, 0) 1) (B := Metric.sphere (2, 0) 1)
    Metric.isClosed_sphere Metric.isClosed_sphere ?_ (curlRes_of_false h).subset left_mem_sphere
    right_mem_sphere
  rw [Set.disjoint_left]
  intro p h1 h2
  have h3 := dist_triangle_left ((-2 : ℝ), (0 : ℝ)) ((2 : ℝ), (0 : ℝ)) p
  rw [Metric.mem_sphere] at h1 h2
  rw [h1, h2] at h3
  simp [Prod.dist_eq, Real.dist_eq] at h3
  norm_num at h3

/-- Each resolution has finitely many circles. -/
noncomputable instance (J : Unit → Bool) : Fintype (ConnectedComponents (curlRes J)) :=
  have : Finite (ConnectedComponents (curlRes J)) :=
    Finite.of_surjective (fun b : Bool => if b then leftCircle J else rightCircle J) fun c => by
      cases h : J () with
      | true => exact ⟨true, (eq_leftCircle h c).symm⟩
      | false =>
        rcases eq_leftCircle_or_eq_rightCircle h c with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
  Fintype.ofFinite _

/-- Value: the `1`-smoothing has one circle. -/
theorem card_of_true {J : Unit → Bool} (h : J () = true) :
    Fintype.card (ConnectedComponents (curlRes J)) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨leftCircle J, eq_leftCircle h⟩

/-- Value: the `0`-smoothing has two circles. -/
theorem card_of_false {J : Unit → Bool} (h : J () = false) :
    Fintype.card (ConnectedComponents (curlRes J)) = 2 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_eq_two_iff]
  exact ⟨leftCircle J, rightCircle J, leftCircle_ne_rightCircle h,
    Set.eq_univ_of_forall fun c => by simpa using eq_leftCircle_or_eq_rightCircle h c⟩

variable (S : Type) [CommRing S]

open Classical in
/-- The edge of the cube of the curl: Khovanov's merge `m` of the two circles of the
`0`-smoothing into the circle of the `1`-smoothing. -/
noncomputable def curlEdge (J : Unit → Bool) (x : Unit) (_ : J x = false) :
    CubeModule S curlRes J →ₗ[S] CubeModule S curlRes (Function.update J x true) :=
  Khovanov.mulAlong S fun _ => leftCircle (Function.update J x true)

open Classical in
/-- The cube of the curl, Khovanov's complex `V ⊗ V → V` of the diagram of the unknot with one
crossing, with the sign `ε` on its edge. -/
noncomputable def curlCube (ε : ℤˣ) : CubeComplex S curlRes (curlEdge S) where
  isSaddleMap J x h := Or.inl ⟨fun _ => leftCircle (Function.update J x true),
    fun c => ⟨leftCircle J, (eq_leftCircle rfl c).symm⟩,
    by rw [card_of_false h, card_of_true rfl], rfl⟩
  sign _ _ := ε
  d_comp_d o i := differential_comp_differential_of_subsingleton S _ _ o i

open Classical in
/-- Lee's cube over the cube of the curl: the edge is Lee's merge `m′` along the same map of
circles. -/
noncomputable def curlLee (ε : ℤˣ) : LeeCube (curlCube S ε) where
  edge' J x _ := mulAlong fun _ => leftCircle (Function.update J x true)
  isSaddlePair _ _ _ := Or.inl ⟨_, rfl, rfl⟩
  d_comp_d o i := differential_comp_differential_of_subsingleton S _ _ o i

/-- The vertex `0` of the cube of the curl, in degree `0`. -/
def curlZero : Vertex Unit 0 0 := ⟨fun _ => false, by simp⟩

/-- The vertex `1` of the cube of the curl, in degree `1`. -/
def curlOne : Vertex Unit 0 (0 + 1) := ⟨fun _ => true, by simp⟩

/-- The two resolutions of the other diagram of the unknot with one crossing `()`: one circle at
the `0`-smoothing, two circles side by side at the `1`-smoothing. -/
def kinkRes (J : Unit → Bool) : Set (ℝ × ℝ) :=
  curlRes fun _ => !J ()

/-- Each resolution has finitely many circles. -/
noncomputable instance (J : Unit → Bool) : Fintype (ConnectedComponents (kinkRes J)) :=
  inferInstanceAs (Fintype (ConnectedComponents (curlRes fun _ => !J ())))

/-- The circle through `(-3, 0)` of the resolution at `J`. -/
def kinkLeft (J : Unit → Bool) : ConnectedComponents (kinkRes J) :=
  leftCircle fun _ => !J ()

open Classical in
/-- The edge of the cube of the kink: Khovanov's split `Δ` of the circle of the `0`-smoothing
into the two circles of the `1`-smoothing, the left one being the old circle. -/
noncomputable def kinkEdge (J : Unit → Bool) (x : Unit) (_ : J x = false) :
    CubeModule S kinkRes J →ₗ[S] CubeModule S kinkRes (Function.update J x true) :=
  Khovanov.comulAlong S (fun _ => kinkLeft J) fun _ => kinkLeft (Function.update J x true)

open Classical in
/-- The cube of the kink, Khovanov's complex `V → V ⊗ V` of the other diagram of the unknot with
one crossing, with the sign `ε` on its edge. -/
noncomputable def kinkCube (ε : ℤˣ) : CubeComplex S kinkRes (kinkEdge S) where
  isSaddleMap J x h := Or.inr ⟨fun _ => kinkLeft J, fun _ => kinkLeft (Function.update J x true),
    fun c => (eq_leftCircle (J := fun _ => !J ()) (by simp [show J () = false from h]) c).symm,
    (card_of_false (J := fun _ => !Function.update J x true ()) rfl).trans
      (congrArg (· + 1)
        (card_of_true (J := fun _ => !J ()) (by simp [show J () = false from h])).symm),
    rfl⟩
  sign _ _ := ε
  d_comp_d o i := differential_comp_differential_of_subsingleton S _ _ o i

open Classical in
/-- Lee's cube over the cube of the kink: the edge is Lee's split `Δ′` along the same maps of
circles. -/
noncomputable def kinkLee (ε : ℤˣ) : LeeCube (kinkCube S ε) where
  edge' J x _ := comulAlong (fun _ => kinkLeft J) fun _ => kinkLeft (Function.update J x true)
  isSaddlePair _ _ _ := Or.inr ⟨_, _, rfl, rfl⟩
  d_comp_d o i := differential_comp_differential_of_subsingleton S _ _ o i

end Curl

end Khovanov.Lee.Sanity
