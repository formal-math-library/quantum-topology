/-
Tests for the writhe of a framed link.
-/
import Canon.Published2.FramedLinkWrithe.Basic
import Canon.Published2.FramedLinkWrithe.Sanity
import Canon.Knot.PairLinkingNumber.Sanity
import Canon.Knot.SelfLinking.Sanity
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.PlaneRecord
import Canon.Lemmas.Legendrian.FramedPushoff

/-!
# Tests for the writhe of a framed link

* The linking number of two disjoint parts of one link is the sum of the linking numbers of the
  components; it is `-1` for the Hopf link and `0` for a trivial link; for disjoint links it is
  symmetric and changes its sign with the orientation of one of them.
* The linking number of a framed link with its push-off by `ε` is the writhe for all small
  `ε > 0`, so the limit in the definition exists; the link itself may be pushed the other way.
* The writhe of a framed knot is its self-linking number, and the writhe of a link is the sum of
  those of its components and of the linking numbers of the ordered pairs of components.
* For the blackboard framing it is the writhe of the diagram.
* It is an invariant of framed isotopy, and it grows by one with each full twist of the framing.
-/

namespace Published2.FramedLinkWrithe

namespace WritheSanity

open Filter Set
open scoped Topology Manifold ContDiff

variable {m n : ℕ}

/-! ### Linking numbers of links and push-offs -/

/-- The linking number of two links by the integrals of Gauss. -/
theorem linkingNumber_eq_of_sum {A : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {k : Fin m → Fin n → ℤ}
    (h : ∀ i j, Knot.linkingIntegral (A i) (B j) = 4 * Real.pi * k i j) :
    linkingNumber A B = ∑ i, ∑ j, k i j := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Knot.LkSanity.lk_eq_curveLinkingNumber,
    Knot.Link.curveLinkingNumber_eq_of_linkingIntegral_eq (h i j)]

/-- The push-off by zero is the link, and the point of parameter `t` is moved by `ε` times the
vector of the framing. -/
theorem pushOff_sub (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (ε : ℝ) (i : Fin n)
    (t : ℝ) : pushOff L ε i t - L.toFun i t = ε • L.framing i t := by
  simp [pushOff, Knot.FramedLink.pushoff]

/-- There is one pair of numbers for all small push-offs. -/
theorem exists_eventually_linkingNumber (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ w : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), linkingNumber L.toFun (pushOff L ε) = w ∧
      ∑ i, ∑ j, Knot.linkingIntegral (L.toFun i) (L.pushoff j ε) = 4 * Real.pi * w := by
  obtain ⟨ε, hε, h⟩ := L.exists_pos_linkingIntegral_pushoff_eq
  have hk : ∀ i j, ∃ k : ℤ,
      Knot.linkingIntegral (L.toFun i) (L.pushoff j ε) = 4 * Real.pi * k := fun i j =>
    Knot.exists_int_linkingIntegral ((L.toLink.contDiff i).of_le ENat.LEInfty.out)
      (((L.toLink.contDiff j).of_le ENat.LEInfty.out).add
        (((L.contDiff_framing j).of_le ENat.LEInfty.out).const_smul ε))
      (L.toLink.periodic i)
      (fun t => by
        simp only [Knot.FramedLink.pushoff]; rw [L.toLink.periodic j t, L.periodic_framing j t])
      (h ε hε le_rfl i j).2.2
  choose k hk using hk
  refine ⟨∑ i, ∑ j, k i j, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
  have e : ∀ i j, Knot.linkingIntegral (L.toFun i) (pushOff L δ j) = 4 * Real.pi * k i j :=
    fun i j => (h δ hδ.1 hδ.2 i j).1.trans (hk i j)
  refine ⟨linkingNumber_eq_of_sum e, ?_⟩
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j

/-! ### Disjoint links -/

section Links

variable {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The linking number of two disjoint parts of one link is the sum of the linking numbers of their
components. -/
theorem linkingNumber_sublink {k : ℕ} (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    {f : Fin m ↪ Fin k} {g : Fin n ↪ Fin k} (h : ∀ i j, f i ≠ g j) :
    linkingNumber (M.sublink f) (M.sublink g) = ∑ i, ∑ j, M.linkingNumber (f i) (g j) :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Knot.LkSanity.lk_eq_linkingNumber M (h i j)

/-- The two components of the Hopf link `hopfLink` have linking number `-1`. -/
theorem linkingNumber_hopfLink :
    linkingNumber (Knot.hopfLink.component 0) (Knot.hopfLink.component 1) = -1 := by
  refine (linkingNumber_sublink Knot.hopfLink fun _ _ => zero_ne_one).trans ?_
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  exact Knot.LinkingNumberSanity.linkingNumber_hopfLink

/-- Two parts of a trivial link have linking number `0`. -/
theorem linkingNumber_unlink {k : ℕ} {f : Fin m ↪ Fin k} {g : Fin n ↪ Fin k}
    (h : ∀ i j, f i ≠ g j) :
    linkingNumber ((Knot.unlink k).sublink f) ((Knot.unlink k).sublink g) = 0 := by
  simp [linkingNumber_sublink _ h, Knot.LinkingNumberSanity.linkingNumber_unlink]

/-- The points of disjoint links are different. -/
private theorem apply_ne (h : Disjoint C.carrier L.carrier) (i : Fin m) (j : Fin n) (s t : ℝ) :
    C i s ≠ L j t := fun e =>
  Set.disjoint_left.1 h (Set.mem_iUnion.2 ⟨i, s, rfl⟩) (Set.mem_iUnion.2 ⟨j, t, e.symm⟩)

/-- The linking number of disjoint links is symmetric. -/
theorem linkingNumber_comm (h : Disjoint C.carrier L.carrier) :
    linkingNumber C L = linkingNumber L C :=
  Finset.sum_comm.trans <| Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Knot.LkSanity.lk_symm ((C.contDiff i).of_le ENat.LEInfty.out)
      ((L.contDiff j).of_le ENat.LEInfty.out) (apply_ne h i j)

/-- Reversing the orientation of one of two disjoint links changes the sign. -/
theorem linkingNumber_reverse (h : Disjoint C.carrier L.carrier) :
    linkingNumber C.reverse L = -linkingNumber C L := by
  rw [linkingNumber, linkingNumber, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => Knot.LkSanity.lk_comp_neg_left
    ((C.contDiff i).of_le ENat.LEInfty.out) ((L.contDiff j).of_le ENat.LEInfty.out)
    (C.periodic i) (L.periodic j) (apply_ne h i j)

end Links

/-! ### The writhe is the linking number with every small push-off -/

/-- An integer that the linking number with the push-off equals for all small `ε > 0` is the
writhe. -/
theorem writhe_eq_of_eventually {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {w : ℤ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), linkingNumber L.toFun (pushOff L ε) = w) : writhe L = w :=
  (tendsto_const_nhds.congr' (h.mono fun _ h => h.symm)).limUnder_eq

/-- **The writhe is the linking number of the link with every small push-off of it.** -/
theorem eventually_linkingNumber_pushOff (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), linkingNumber L.toFun (pushOff L ε) = writhe L := by
  obtain ⟨w, hw⟩ := exists_eventually_linkingNumber L
  rw [writhe_eq_of_eventually (hw.mono fun _ h => h.1)]
  exact hw.mono fun _ h => h.1

/-- The writhe by the integrals of Gauss: it is `w` exactly when the integrals of all components
with all pushed components add up to `4π w`, for all small `ε > 0`. -/
theorem writhe_eq_iff {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {w : ℤ} :
    writhe L = w ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ i, ∑ j, Knot.linkingIntegral (L.toFun i) (L.pushoff j ε) = 4 * Real.pi * w := by
  obtain ⟨v, hv⟩ := exists_eventually_linkingNumber L
  rw [writhe_eq_of_eventually (hv.mono fun _ h => h.1)]
  constructor
  · rintro rfl
    exact hv.mono fun _ h => h.2
  · intro h
    obtain ⟨ε, h1, h2⟩ := (hv.and h).exists
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast mul_left_cancel₀ hpi (h1.2.symm.trans h2)

/-- A framed link without components has writhe `0`. -/
theorem writhe_of_isEmpty (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0) : writhe L = 0 :=
  writhe_eq_of_eventually (Eventually.of_forall fun _ => by simp [linkingNumber])

/-! ### Knots, components and diagrams -/

/-- **The writhe of a framed knot is its self-linking number.** -/
theorem isSelfLinkingNumber_writhe (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    K.IsSelfLinkingNumber (writhe K) := by
  obtain ⟨z, hz, -⟩ := Knot.FramedLink.SelfLinkingSanity.existsUnique_isSelfLinkingNumber K
  obtain ⟨ε, hε, h⟩ :=
    Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_iff_linkingIntegral.1 hz
  have e : writhe K = z := writhe_eq_iff.2 (by
    filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    exact h δ hδ.1 hδ.2)
  rwa [e]

/-- **The writhe of a link is the sum of all entries of its linking matrix**: the writhes of the
components on the diagonal and the linking numbers of the ordered pairs of components off it. -/
theorem writhe_eq_sum (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    writhe L = ∑ i, (writhe (L.componentKnot i) +
      ∑ j ∈ Finset.univ.erase i, L.toLink.linkingNumber i j) := by
  obtain ⟨δ, hδ, h⟩ := L.exists_pos_linkingIntegral_pushoff_eq
  refine writhe_eq_of_eventually ?_
  filter_upwards [Ioc_mem_nhdsGT hδ,
    eventually_all.2 fun i => eventually_linkingNumber_pushOff (L.componentKnot i)] with ε hε hw
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj => ?_)
  · rw [← hw i]
    simp only [linkingNumber, Finset.univ_unique, Finset.sum_singleton]
    rfl
  · have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [← Knot.LkSanity.lk_eq_linkingNumber L.toLink hij, Knot.LkSanity.lk_eq_curveLinkingNumber,
      Knot.LkSanity.lk_eq_curveLinkingNumber, Knot.curveLinkingNumber, Knot.curveLinkingNumber]
    exact congrArg (fun x : ℝ => round (x / (4 * Real.pi))) ((h ε hε.1 hε.2 i j).2.1 hij)

/-- **For the blackboard framing the writhe is that of the diagram**, the sum of the signs of all
crossings. -/
theorem writhe_of_isBlackboard {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsBlackboard) {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf L.toLink) :
    writhe L = D.writhe := by
  refine writhe_eq_iff.2 (hD.eventually_sum_linkingIntegral_add_vertical.mono fun ε hε => ?_)
  rw [← hε]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (Knot.linkingIntegral _) (funext fun t => ?_)
  simp only [Knot.FramedLink.pushoff, hL j t]
  rfl

/-! ### Invariance and twists -/

/-- The writhe is an invariant of framed isotopy. -/
theorem writhe_eq_of_isotopic {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : writhe L = writhe L' := by
  refine writhe_eq_iff.2 ?_
  filter_upwards [h.eventually_sum_linkingIntegral_pushoff_eq,
    writhe_eq_iff.1 (rfl : writhe L' = _)] with ε h1 h2 using h1.trans h2

/-- **Each full twist of the framing adds one**: turning the framing of the component `i` by `k i`
more full twists raises the writhe by the sum of the `k i`. -/
theorem writhe_twist (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n → ℤ) :
    writhe (L.twist k) = writhe L + ∑ i, k i := by
  rw [writhe_eq_sum, writhe_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := isSelfLinkingNumber_writhe ((L.twist k).componentKnot i)
  have h2 := Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_twist
    (isSelfLinkingNumber_writhe (L.componentKnot i)) fun _ => k i
  have e : (L.twist k).componentKnot i = (L.componentKnot i).twist fun _ => k i := rfl
  rw [e] at h1
  have h3 := Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique h1 h2
  rw [e, h3]
  simp only [Knot.FramedLink.twist_toLink]
  ring

/-! ### Pushing both ways -/

/-- The linking number is the same if the two copies are pushed off on the two sides of the link,
by `-ε` and by `ε`. -/
theorem eventually_linkingNumber_pushOff_neg (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), linkingNumber (pushOff L (-ε)) (pushOff L ε) = writhe L := by
  obtain ⟨δ, hδ, hband, -⟩ := L.exists_pos_band
  filter_upwards [Ioc_mem_nhdsGT hδ, eventually_linkingNumber_pushOff L] with ε hε hw
  rw [← hw]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Knot.LkSanity.lk_eq_curveLinkingNumber, Knot.LkSanity.lk_eq_curveLinkingNumber,
    Knot.curveLinkingNumber, Knot.curveLinkingNumber]
  refine congrArg (fun x : ℝ => round (x / (4 * Real.pi))) ?_
  have hC : ∀ i, ContDiff ℝ 2 (L.toFun i) := fun i => (L.toLink.contDiff i).of_le ENat.LEInfty.out
  have hV : ∀ i, ContDiff ℝ 2 (L.framing i) := fun i =>
    (L.contDiff_framing i).of_le ENat.LEInfty.out
  have key := GaussLinking.gaussLinking_eq_of_disjoint_on_uIcc (T := 2 * Real.pi)
    (c₁ := fun e s => Knot.coords3 (L.toFun i s + e • L.framing i s))
    (c₂ := fun _ t => Knot.coords3 (L.toFun j t + ε • L.framing j t))
    (Knot.coords3.contDiff.comp (((hC i).comp contDiff_snd).add
      (contDiff_fst.smul ((hV i).comp contDiff_snd))))
    (Knot.coords3.contDiff.comp (((hC j).comp contDiff_snd).add
      (((hV j).comp contDiff_snd).const_smul ε)))
    (fun e s => by rw [L.toLink.periodic i s, L.periodic_framing i s])
    (fun _ t => by rw [L.toLink.periodic j t, L.periodic_framing j t])
    (u := -ε) (u' := 0) fun e he s t h => by
      rw [uIcc_of_le (by linarith [hε.1])] at he
      obtain ⟨-, h2, -⟩ := hband i j s t e ε
        (abs_le.2 ⟨by linarith [he.1, hε.2], by linarith [he.2]⟩)
        (by rw [abs_of_pos hε.1]; exact hε.2) (Knot.coords3_injective h)
      linarith [he.2, hε.1]
  simp only [zero_smul, add_zero] at key
  exact key

/-! ### Values -/

/-- The left trefoil with the blackboard framing has writhe `-3`, the right one writhe `3`. -/
theorem writhe_trefoil {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsBlackboard) :
    (K.toLink = Knot.leftTrefoil → writhe K = -3) ∧
      (K.toLink = Knot.rightTrefoil → writhe K = 3) :=
  ⟨fun h => Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique
      (isSelfLinkingNumber_writhe K)
      (Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_leftTrefoil hK h),
    fun h => Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique
      (isSelfLinkingNumber_writhe K)
      (Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_rightTrefoil hK h)⟩

/-- The writhe counts the linking of different components twice: the Hopf link `hopfLink`, of
linking number `-1`, with framings `0` on both components has writhe `-2`. -/
theorem writhe_hopfLink {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2}
    (hL : L.toLink = Knot.hopfLink) (h : ∀ i, (L.componentKnot i).IsSelfLinkingNumber 0) :
    writhe L = -2 := by
  have h0 : ∀ i, writhe (L.componentKnot i) = 0 := fun i =>
    Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique
      (isSelfLinkingNumber_writhe _) (h i)
  rw [writhe_eq_sum, hL, Fin.sum_univ_two, h0, h0]
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [e0, e1, Finset.sum_singleton, Finset.sum_singleton,
    Knot.LinkingNumberSanity.linkingNumber_hopfLink,
    Knot.LinkingNumberSanity.linkingNumber_hopfLink_swap]
  norm_num

/-! ### The other definitions -/

/-- The writhe is that of the link of the 3-sphere, `Published2.FramedLink.writhe`, whose components
have their own writhes as framings. -/
theorem writhe_toSphere (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    FramedLink.writhe (Knot.IntFramedLink.toSphere
      ⟨L.toLink, fun i => writhe (L.componentKnot i)⟩) 1 = writhe L := by
  rw [writhe_eq_sum, FramedLink.WritheSanity.writhe_eq_sum_add_sum, Finset.sum_add_distrib]
  simp [Knot.IntFramedLink.toSphere]

end WritheSanity

end Published2.FramedLinkWrithe
