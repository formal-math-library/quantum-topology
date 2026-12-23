import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeBand
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeColours

/-!
# Probes in the box of a vertex

When all edges are cut each piece of the probes can be read in the sheet of its vertex: near a port
the band is the sheet. In a box of a sheet lie the pieces of its vertex and no others.

## Main definitions

* `Canon.Skein.vertexBox`: the box.
* `Canon.Skein.ProbeBoxes.sheetPiece`, `sheetBox`: the pieces in the coordinates of the sheets.

## Main statements

* `Canon.Skein.ProbeBoxes.picture_cutAll`: the picture with all edges cut, read in the sheets.
* `Canon.Skein.ProbeBoxes.restrict_picture_vertex`, `restrict_picture_absent`,
  `restrict_picture_vertex_compl`: the pictures inside and outside the box.
* `Canon.Skein.ProbeBoxes.graphAgreesWith_vertex`: graphs in relations in the box of a vertex.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology
open CategoryTheory

namespace Canon.Skein

open RibbonExamples (Space)
open ProbeLayout

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

section Shift

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N]

/-- Charts that agree near points of the drawing plane have the same differential there on the
vectors of the plane. -/
lemma tangentMap_eq_of_plane {χ χ' : Space → N} (hχ : MDifferentiable (𝓡 3) I χ)
    (hχ' : MDifferentiable (𝓡 3) I χ') {p p' v : Space} (hv : v 2 = 0) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x y : ℝ, |x| < ε → |y| < ε → χ (p + !₂[x, y, 0]) = χ' (p' + !₂[x, y, 0])) :
    tangentMap (𝓡 3) I χ ⟨p, v⟩ = tangentMap (𝓡 3) I χ' ⟨p', v⟩ := by
  have key : ∀ (φ : Space → N) (q : Space), MDifferentiable (𝓡 3) I φ →
      (mfderiv 𝓘(ℝ) I (fun r : ℝ => φ (q + r • v)) 0 (1 : ℝ) : E) =
        mfderiv (𝓡 3) I φ q v := fun φ q hφ => by
    have hd : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
    have hm : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun r : ℝ => q + r • v) 0
        (ContinuousLinearMap.toSpanSingleton ℝ v) :=
      hd.hasFDerivAt.hasMFDerivAt
    have hq : (fun r : ℝ => q + r • v) 0 = q := by simp
    have hcomp := HasMFDerivAt.comp (0 : ℝ) (hφ _).hasMFDerivAt hm
    rw [show (fun r : ℝ => φ (q + r • v)) = φ ∘ fun r : ℝ => q + r • v from rfl, hcomp.mfderiv]
    show mfderiv (𝓡 3) I φ (q + (0 : ℝ) • v) ((1 : ℝ) • v) = _
    rw [one_smul, zero_smul, add_zero]
  have hev : (fun r : ℝ => χ (p + r • v)) =ᶠ[𝓝 0] fun r => χ' (p' + r • v) := by
    have hlim : ∀ i, ∀ᶠ r : ℝ in 𝓝 0, |r * v i| < ε := fun i =>
      ((continuous_id.mul continuous_const).abs.tendsto' (0 : ℝ) 0 (by simp)).eventually
        (Iio_mem_nhds hε)
    filter_upwards [hlim 0, hlim 1] with r h0 h1
    have e : r • v = !₂[r * v 0, r * v 1, 0] := by
      ext i
      fin_cases i <;> simp [hv]
    rw [e]
    exact h _ _ h0 h1
  have h0 : χ p = χ' p' := by simpa using hev.eq_of_nhds
  have hd : (mfderiv (𝓡 3) I χ p v : E) = mfderiv (𝓡 3) I χ' p' v := by
    exact (key χ p hχ).symm.trans
      ((DFunLike.congr_fun hev.mfderiv_eq (1 : ℝ)).trans (key χ' p' hχ'))
  exact congrArg₂ (fun (a : N) (b : E) => (⟨a, b⟩ : TangentBundle I N)) h0 hd

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A strand in the drawing plane, shifted within it, has the same picture in a chart that agrees
with the first near it. -/
lemma map_picture_shift {χ χ' : Space → N} (hχ : MDifferentiable (𝓡 3) I χ)
    (hχ' : MDifferentiable (𝓡 3) I χ') {S S' : StepStrand κ} {δ : Space}
    (htip : S'.tip = S.tip) (hwidth : S'.width = S.width)
    (hlo : S'.lo = S.lo + δ 1) (hhi : S'.hi = S.hi + δ 1)
    (hpt : ∀ y ∈ Icc S.lo S.hi, S'.point (y + δ 1) = S.point y + δ)
    (hsl : ∀ y ∈ Icc S.lo S.hi, S'.slope (y + δ 1) = S.slope y ∧ S.slope y 2 = 0)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ y ∈ Icc S.lo S.hi, ∀ x z : ℝ, |x| < ε → |z| < ε →
      χ (S.point y + !₂[x, z, 0]) = χ' (S.point y + δ + !₂[x, z, 0])) :
    ((S.picture : SpacePicture κ Coupon).map χ : RibbonPicture κ Coupon I N) =
      (S'.picture : SpacePicture κ Coupon).map χ' := by
  have hup : S'.up = S.up := congrArg Prod.snd htip
  have hcol : S'.colour = S.colour := congrArg Prod.fst htip
  have hh : ∀ t, S'.height t = S.height t + δ 1 := fun t => by
    cases hu : S.up <;> simp [StepStrand.height, hup, hu, hlo, hhi] <;> ring
  have hrate : S'.rate = S.rate := by
    cases hu : S.up <;> simp [StepStrand.rate, hup, hu, hlo, hhi]
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      ((tangentMap (𝓡 3) I χ (S.band t), tangentMap (𝓡 3) I χ ⟨(S.band t).proj,
        r • (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (S.band u).proj) (Icc 0 1) t (1 : ℝ) : Space)⟩,
        S.colour) : RibbonPoint κ I N) =
      (tangentMap (𝓡 3) I χ' (S'.band t), tangentMap (𝓡 3) I χ' ⟨(S'.band t).proj,
        r • (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (S'.band u).proj) (Icc 0 1) t (1 : ℝ) : Space)⟩,
        S'.colour) := by
    intro t ht r
    have hy := S.bijOn_height.mapsTo ht
    have hp : (S'.band t).proj = S.point (S.height t) + δ := by
      show S'.point (S'.height t) = _
      rw [hh, hpt _ hy]
    rw [S.velocity_band ht, S'.velocity_band ht, hh, (hsl _ hy).1, hrate, hp, hcol]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show tangentMap (𝓡 3) I χ ⟨S.point (S.height t), S.framing⟩ =
        tangentMap (𝓡 3) I χ' ⟨S'.point (S'.height t), S'.framing⟩
      rw [hh, hpt _ hy, show S'.framing = S.framing by
        simp [StepStrand.framing, hup, hwidth]]
      refine tangentMap_eq_of_plane hχ hχ' ?_ hε (h _ hy)
      cases hu : S.up <;> simp [StepStrand.framing, hu]
    · refine tangentMap_eq_of_plane hχ hχ' ?_ hε (h _ hy)
      show r * (S.rate * S.slope (S.height t) 2) = 0
      rw [(hsl _ hy).2, mul_zero, mul_zero]
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ((image_empty _).trans (image_empty _).symm)
  · rintro ⟨_, ⟨t, ht, r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, r, hr, rfl⟩, (key t ht r).symm⟩
  · rintro ⟨_, ⟨t, ht, r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, r, hr, rfl⟩, key t ht r⟩

end Shift

/-- The box of a sheet with `n` ports. -/
def vertexBox (n : ℕ) : Set Space :=
  {z | -2 ≤ z 0 ∧ z 0 ≤ n + 1 ∧ -4 ≤ z 1 ∧ z 1 ≤ n + 4 ∧ |z 2| ≤ 1}

/-- The factors that take the cube to the box of a sheet with `n` ports. -/
def vertexScale (n : ℕ) : Fin 3 → ℝ := ![((n : ℝ) + 3) / 2, ((n : ℝ) + 8) / 2, 1]

/-- The middle of the box of a sheet with `n` ports. -/
def vertexCentre (n : ℕ) : Space := !₂[((n : ℝ) - 1) / 2, (n : ℝ) / 2, 0]

/-- The factors are positive. -/
lemma vertexScale_pos (n : ℕ) (i : Fin 3) : 0 < vertexScale n i := by
  fin_cases i <;> simp [vertexScale] <;> positivity

/-- The box is the scaled cube. -/
lemma image_axisAffine_vertexScale (n : ℕ) :
    axisAffine (vertexScale n) (vertexCentre n) '' closedBox = vertexBox n := by
  rw [image_axisAffine_closedBox (vertexScale_pos n)]
  ext p
  simp only [mem_ofPred_eq, vertexBox, Fin.forall_fin_succ, abs_le, vertexScale, vertexCentre]
  simp
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h5⟩

variable {o : ManifoldOrientation I N} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set N} {P : ProbeCharts o endPoint low} {κ : Type u}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace ProbeLayout

/-- An arc of a low strand does not depend on the proofs in the place of its port. -/
private lemma lowArc_congr {n m : ℕ} (i : Fin n) (j : Fin m) (h : n = m) (h' : (i : ℕ) = j)
    (s : Bool) (x : κ) : lowArc i s x = lowArc j s x := by
  subst h
  rw [Fin.ext h']

/-- An arc of a high strand does not depend on the proofs in the place of its port. -/
private lemma highArc_congr {n m : ℕ} (i : Fin n) (j : Fin m) (h : n = m) (h' : (i : ℕ) = j)
    (s : Bool) (x : κ) : highArc i s x = highArc j s x := by
  subst h
  rw [Fin.ext h']

/-- A square of a port is that of the port at the origin, moved. -/
lemma portSquare_map_eq (s : Bool) (c h : ℝ) (k : Fin 3) (a : CouponLabel κ Coupon) (p : ℝ × ℝ) :
    (portSquare s c h k a).map p = (portSquare s 0 0 k a).map p + !₂[c, h, 0] := by
  ext i
  fin_cases k <;> cases s <;> fin_cases i <;>
    simp [portSquare, turnSquare, passSquare, endSquare, rectangle, FlatSquare.map,
      RibbonExamples.flatCoupon_apply] <;> ring

end ProbeLayout

/-- The vertex in whose sheet a strand is read when all edges are cut. -/
def ProbeStrand.vertex (endPoint : Edge × Bool → Vertex) : ProbeStrand Edge → Vertex
  | .arc a _ => endPoint a
  | .loop e _ => endPoint (e, false)
  | .cut a _ => endPoint a

/-- The vertex in whose sheet a square is read when all edges are cut. -/
def ProbeSquare.vertex (endPoint : Edge × Bool → Vertex) : ProbeSquare Vertex Edge → Vertex
  | .frame v _ => v
  | .port a _ => endPoint a
  | .loop e _ => endPoint (e, false)
  | .close a => endPoint a

namespace ProbeMode

/-- The strands present when all edges are cut are those at the vertices present. -/
lemma hasStrand_cutAll {S : Set Vertex} {i : ProbeStrand Edge} :
    (cutAll endPoint S).HasStrand i ↔ i.vertex endPoint ∈ S ∧ ∀ e k, i ≠ .loop e k := by
  rcases i with ⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩ <;> simp [HasStrand, cutAll, ProbeStrand.vertex]

/-- The squares present when all edges are cut are those at the vertices present. -/
lemma hasSquare_cutAll {S : Set Vertex} {c : ProbeSquare Vertex Edge} :
    (cutAll endPoint S).HasSquare c ↔ c.vertex endPoint ∈ S ∧ ∀ e k, c ≠ .loop e k := by
  rcases c with ⟨v, l⟩ | ⟨a, t⟩ | ⟨e, k⟩ | a <;> simp [HasSquare, cutAll, ProbeSquare.vertex]

end ProbeMode

namespace ProbeBoxes

variable (B : ProbeBoxes P κ Coupon)

/-- A strand in the coordinates of the sheet of its vertex, for cut edges. -/
def sheetPiece : ProbeStrand Edge → StepStrand κ
  | .cut a k => cutStrand a.2 (P.index a : ℕ) (P.index a : ℕ) (B.lowColour a.1)
      (B.highColour a.1) k
  | .arc a l => B.strand (.arc a l)
  | .loop e k => B.strand (.loop e k)

/-- A square in the coordinates of the sheet of its vertex, for cut edges. -/
def sheetBox : ProbeSquare Vertex Edge → FlatSquare κ Coupon
  | .port a true => turnSquare a.2 (P.index a : ℕ) (P.index a : ℕ) (B.portBox a).turnLabel
  | .port a false => passSquare a.2 (P.index a : ℕ) (P.index a : ℕ) (B.portBox a).passLabel
  | .close a => endSquare a.2 (P.index a : ℕ) (P.index a : ℕ) (B.portBox a).bandLabel
  | .frame v l => B.square (.frame v l)
  | .loop e k => B.square (.loop e k)

/-- A square of a port in its band is the one in the sheet of its vertex. -/
private lemma band_portSquare (a : Edge × Bool) (k : Fin 3) (L : CouponLabel κ Coupon)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    P.band a.1 ((portSquare a.2 0 (portLevel a.2) k L).map p) =
      P.sheet (endPoint a) ((portSquare a.2 (P.index a : ℕ) (P.index a : ℕ) k L).map p) := by
  rw [portSquare_map_eq, portSquare_map_eq a.2 (P.index a : ℕ)]
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := portSquare_mem a.2 0 0 k L ⟨p, hp⟩
  simp only [sub_zero] at h1 h2 h3 h4 h5
  generalize (portSquare a.2 0 0 k L).map p = z at h1 h2 h3 h4 h5 ⊢
  have hu : unit = 1 / 128 := rfl
  have e₁ : z + !₂[0, portLevel a.2, 0] = !₂[z 0, portLevel a.2 + z 1, 0] := by
    ext i
    fin_cases i <;> simp [h5, add_comm]
  have e₂ : z + !₂[((P.index a : ℕ) : ℝ), ((P.index a : ℕ) : ℝ), 0] =
      !₂[((P.index a : ℕ) : ℝ) + z 0, ((P.index a : ℕ) : ℝ) + z 1, 0] := by
    ext i
    fin_cases i <;> simp [h5, add_comm]
  rw [e₁, e₂]
  refine P.band_port a ?_ ?_ <;> rw [abs_le] <;> fin_cases k <;>
    rcases Bool.eq_false_or_eq_true a.2 with hs | hs <;>
      simp [hu, hs] at h1 h2 h3 h4 <;> constructor <;> linarith

/-- A strand of the end of a cut band has the same picture in the sheet of its vertex. -/
private lemma picture_cut (a : Edge × Bool) (k : Fin 2) :
    (((B.strand (.cut a k)).picture : SpacePicture κ Coupon).map (P.band a.1) :
        RibbonPicture κ Coupon I N) =
      ((B.sheetPiece (.cut a k)).picture : SpacePicture κ Coupon).map (P.sheet (endPoint a)) := by
  have hu : unit = 1 / 128 := rfl
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := cutStrand_data a.2 0 (portLevel a.2) (B.lowColour a.1)
    (B.highColour a.1) k
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := cutStrand_data a.2 ((P.index a : ℕ) : ℝ) ((P.index a : ℕ) : ℝ)
    (B.lowColour a.1) (B.highColour a.1) k
  set i : ℝ := ((P.index a : ℕ) : ℝ) with hi
  set S := cutStrand a.2 0 (portLevel a.2) (B.lowColour a.1) (B.highColour a.1) k with hS
  set S' := cutStrand a.2 i i (B.lowColour a.1) (B.highColour a.1) k with hS'
  have hx : S.x = fun _ => ![-2 * unit, 2 * unit] k := funext fun t => by rw [(h4 t).1, zero_add]
  have hx' : S'.x = fun _ => i + ![-2 * unit, 2 * unit] k := funext fun t => (g4 t).1
  have hw : S.w = fun _ => 0 := funext fun t => (h4 t).2
  have hw' : S'.w = fun _ => 0 := funext fun t => (g4 t).2
  refine map_picture_shift (δ := !₂[i, i - portLevel a.2, 0])
    ((P.isPositiveEmbedding_band a.1).2.1.mdifferentiable (by simp))
    ((P.isPositiveEmbedding_sheet (endPoint a)).2.1.mdifferentiable (by simp))
    (g3.trans h3.symm) ?_ ?_ ?_ (fun y _ => ?_) (fun y _ => ?_) (ε := 1 / 200) (by norm_num)
    (fun y hy x z hx0 hz0 => ?_)
  · simp only [strand, sheetPiece]
    fin_cases k <;> rcases Bool.eq_false_or_eq_true a.2 with hs | hs <;> simp [hs] <;> rfl
  · show S'.lo = S.lo + _
    rw [g1, h1]
    simp
    ring
  · show S'.hi = S.hi + _
    rw [g2, h2]
    simp
    ring
  · show S'.point _ = S.point y + _
    simp only [StepStrand.point, hx, hx', hw, hw']
    ext j
    fin_cases j <;> simp [add_comm]
  · show S'.slope _ = S.slope y ∧ S.slope y 2 = 0
    simp [StepStrand.slope, hx, hx', hw, hw']
  · change y ∈ Icc S.lo S.hi at hy
    show P.band a.1 (S.point y + _) = P.sheet _ (S.point y + _ + _)
    have e₁ : S.point y + !₂[x, z, 0] = !₂[![-2 * unit, 2 * unit] k + x,
        portLevel a.2 + (y - portLevel a.2 + z), 0] := by
      simp only [StepStrand.point, hx, hw]
      ext j
      fin_cases j <;> simp <;> ring
    have e₂ : S.point y + !₂[i, i - portLevel a.2, 0] + !₂[x, z, 0] =
        !₂[i + (![-2 * unit, 2 * unit] k + x), i + (y - portLevel a.2 + z), 0] := by
      simp only [StepStrand.point, hx, hw]
      ext j
      fin_cases j <;> simp <;> ring
    rw [e₁, e₂]
    rw [h1, h2, mem_Icc] at hy
    rw [abs_lt] at hx0 hz0
    refine P.band_port a ?_ ?_ <;> rw [abs_le] <;> fin_cases k <;>
      rcases Bool.eq_false_or_eq_true a.2 with hs | hs <;>
        simp [hu, hs] at hy ⊢ <;> constructor <;> linarith

/-- With all edges cut the picture of a mode can be read in the sheets. -/
theorem picture_cutAll (S : Set Vertex) :
    B.picture (.cutAll endPoint S) =
      (layoutPicture (fun i : {i // (ProbeMode.cutAll endPoint S).HasStrand i} =>
          P.sheet (i.1.vertex endPoint)) (fun i => B.sheetPiece i.1)
        (fun c : {c // (ProbeMode.cutAll endPoint S).HasSquare c} =>
          P.sheet (c.1.vertex endPoint)) (fun c => B.sheetBox c.1) :
        RibbonPicture κ Coupon I N) := by
  refine Prod.ext (iUnion_congr fun i => congrArg Prod.fst ?_) (congrArg range (funext fun c => ?_))
  · obtain ⟨i, hi⟩ := i
    rcases i with ⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩
    · rfl
    · exact absurd rfl ((ProbeMode.hasStrand_cutAll.1 hi).2 e k)
    · exact B.picture_cut a k
  · obtain ⟨c, hc⟩ := c
    rcases c with ⟨v, l⟩ | ⟨a, _ | _⟩ | ⟨e, k⟩ | a
    · rfl
    · exact Prod.ext (funext fun p => band_portSquare a 1 (B.portBox a).passLabel p.2)
        (by simp [square, sheetBox, passSquare, rectangle]; cases a.2 <;> rfl)
    · exact Prod.ext (funext fun p => band_portSquare a 0 (B.portBox a).turnLabel p.2)
        (by simp [square, sheetBox, turnSquare, rectangle]; cases a.2 <;> rfl)
    · exact absurd rfl ((ProbeMode.hasSquare_cutAll.1 hc).2 e k)
    · exact Prod.ext (funext fun p => band_portSquare a 2 (B.portBox a).bandLabel p.2)
        (by simp [square, sheetBox, endSquare, rectangle]; cases a.2 <;> rfl)

/-- The strands read in a sheet lie in its box. -/
theorem sheetPiece_mem {i : ProbeStrand Edge} (hi : ∀ e k, i ≠ .loop e k) {y : ℝ}
    (hy : y ∈ Icc (B.sheetPiece i).lo (B.sheetPiece i).hi) :
    (B.sheetPiece i).point y ∈ vertexBox (P.degree (i.vertex endPoint)) := by
  have hu : unit = 1 / 128 := rfl
  rcases i with ⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩
  · have hn := port_succ_le (P.index a)
    have h0 : (0 : ℝ) ≤ (P.index a : ℕ) := Nat.cast_nonneg _
    cases l
    · obtain ⟨e1, e2, -, e4⟩ := highArc_data (P.index a) a.2 (B.highColour a.1)
      obtain ⟨⟨x1, x2⟩, -⟩ := highArc_x (P.index a) a.2 (B.highColour a.1) y
      change y ∈ Icc (highArc _ _ _).lo (highArc _ _ _).hi at hy
      rw [e1, e2] at hy
      show -2 ≤ (highArc _ _ _).x y ∧ _ ≤ _ ∧ -4 ≤ y ∧ y ≤ _ ∧ |(highArc _ _ _).w y| ≤ 1
      rw [e4]
      obtain ⟨y1, y2⟩ := hy
      refine ⟨by linarith, ?_, by linarith, ?_, by simp⟩
      · show (highArc (P.index a) a.2 (B.highColour a.1)).x y ≤ (P.degree (endPoint a) : ℝ) + 1
        linarith
      · show y ≤ (P.degree (endPoint a) : ℝ) + 4
        rcases Bool.eq_false_or_eq_true a.2 with hs | hs <;> simp [hs] at y2 <;> linarith
    · obtain ⟨e1, e2, -, e4⟩ := lowArc_data (P.index a) a.2 (B.lowColour a.1)
      obtain ⟨⟨x1, x2⟩, -⟩ := lowArc_x (P.index a) a.2 (B.lowColour a.1) y
      change y ∈ Icc (lowArc _ _ _).lo (lowArc _ _ _).hi at hy
      rw [e1, e2] at hy
      show -2 ≤ (lowArc _ _ _).x y ∧ _ ≤ _ ∧ -4 ≤ y ∧ y ≤ _ ∧ |(lowArc _ _ _).w y| ≤ 1
      rw [e4]
      obtain ⟨y1, y2⟩ := hy
      refine ⟨by linarith, ?_, ?_, ?_, by simp⟩
      · show (lowArc (P.index a) a.2 (B.lowColour a.1)).x y ≤ (P.degree (endPoint a) : ℝ) + 1
        linarith
      · rcases Bool.eq_false_or_eq_true a.2 with hs | hs <;> simp [hs] at y1 <;> linarith
      · show y ≤ (P.degree (endPoint a) : ℝ) + 4
        linarith
  · exact absurd rfl (hi e k)
  · have hn := port_succ_le (P.index a)
    have h0 : (0 : ℝ) ≤ (P.index a : ℕ) := Nat.cast_nonneg _
    obtain ⟨⟨e1, e2⟩, -, e4⟩ := cutStrand_data a.2 ((P.index a : ℕ) : ℝ) ((P.index a : ℕ) : ℝ)
      (B.lowColour a.1) (B.highColour a.1) k
    change y ∈ Icc (cutStrand _ _ _ _ _ _).lo (cutStrand _ _ _ _ _ _).hi at hy
    rw [e1, e2] at hy
    show -2 ≤ (cutStrand _ _ _ _ _ _).x y ∧ (cutStrand _ _ _ _ _ _).x y ≤ _ ∧ -4 ≤ y ∧ y ≤ _ ∧
      |(cutStrand _ _ _ _ _ _).w y| ≤ 1
    rw [(e4 y).1, (e4 y).2]
    obtain ⟨y1, y2⟩ := hy
    show _ ∧ _ ≤ (P.degree (endPoint a) : ℝ) + 1 ∧ _ ∧ y ≤ (P.degree (endPoint a) : ℝ) + 4 ∧ _
    fin_cases k <;> rcases Bool.eq_false_or_eq_true a.2 with hs | hs <;>
      simp [hu, hs] at y1 y2 ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The squares read in a sheet lie in its box. -/
theorem sheetBox_mem {c : ProbeSquare Vertex Edge} (hc : ∀ e k, c ≠ .loop e k) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (B.sheetBox c).map p ∈ vertexBox (P.degree (c.vertex endPoint)) := by
  have hu : unit = 1 / 128 := rfl
  have hport : ∀ (a : Edge × Bool) (k : Fin 3) (L : CouponLabel κ Coupon),
      (portSquare a.2 (P.index a : ℕ) (P.index a : ℕ) k L).map p ∈
        vertexBox (P.degree (endPoint a)) := fun a k L => by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ :=
      portSquare_mem a.2 ((P.index a : ℕ) : ℝ) ((P.index a : ℕ) : ℝ) k L ⟨p, hp⟩
    have hn := port_succ_le (P.index a)
    have h0 : (0 : ℝ) ≤ (P.index a : ℕ) := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_, ?_, by rw [h5]; simp⟩ <;> fin_cases k <;>
      rcases Bool.eq_false_or_eq_true a.2 with hs | hs <;>
        simp [hu, hs] at h1 h2 h3 h4 ⊢ <;> linarith
  rcases c with ⟨v, l⟩ | ⟨a, _ | _⟩ | ⟨e, k⟩ | a
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := (B.sheetBox (.frame v l)).map_mem ⟨p, hp⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      cases l <;> simp [sheetBox, square, lowSquare, highSquare, rectangle, ProbeSquare.vertex]
        at h1 h2 h3 h4 h5 ⊢ <;>
      first | linarith [Nat.cast_nonneg (α := ℝ) (P.degree v)] | simp [h5]
  · exact hport a 1 _
  · exact hport a 0 _
  · exact absurd rfl (hc e k)
  · exact hport a 2 _

/-- The end at a position of a vertex. -/
private lemma ends_getElem {v : Vertex} {a : Edge × Bool} (hv : endPoint a = v) {j : ℕ}
    (hj : j < (P.ends v).length) (h : j = (P.index a : ℕ)) : (P.ends v)[j] = a := by
  subst hv h
  simp only [ProbeCharts.ends, List.getElem_ofFn]
  exact P.portAt_index a

/-- The pieces of a vertex in the coordinates of its sheet are those of its drawing. -/
private lemma sheetStrand_eq {v : Vertex} {a : Edge × Bool} (hv : endPoint a = v)
    {j : Fin ((P.ends v).map B.portBox).length} (hj : (j : ℕ) = (P.index a : ℕ)) :
    (sheetStrand ((P.ends v).map B.portBox) (j, 0) = B.strand (.arc a true) ∧
      sheetStrand ((P.ends v).map B.portBox) (j, 1) = B.strand (.arc a false) ∧
      sheetStrand ((P.ends v).map B.portBox) (j, 2) = B.sheetPiece (.cut a 0) ∧
      sheetStrand ((P.ends v).map B.portBox) (j, 3) = B.sheetPiece (.cut a 1)) ∧
    ∀ high low : CouponLabel κ Coupon,
      sheetSquare ((P.ends v).map B.portBox) high low (.inr (j, 0)) = B.sheetBox (.port a true) ∧
      sheetSquare ((P.ends v).map B.portBox) high low (.inr (j, 1)) =
        B.sheetBox (.port a false) ∧
      sheetSquare ((P.ends v).map B.portBox) high low (.inr (j, 2)) = B.sheetBox (.close a) := by
  have hlen : ((P.ends v).map B.portBox).length = P.degree (endPoint a) := by
    simp [ProbeCharts.ends, hv]
  have hp : ((P.ends v).map B.portBox)[j] = B.portBox a := by
    rw [Fin.getElem_fin, List.getElem_map, ends_getElem hv _ hj]
  have hs : (B.portBox a).side = a.2 ∧ (B.portBox a).lowColour = B.lowColour a.1 ∧
      (B.portBox a).highColour = B.highColour a.1 := by
    obtain ⟨e, _ | _⟩ := a <;> exact ⟨rfl, rfl, rfl⟩
  have hj' : ((j : ℕ) : ℝ) = (P.index a : ℕ) := by rw [hj]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun high low => ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [sheetStrand, sheetSquare, hp, hs, hj', Sum.elim_inr] <;>
    first
      | exact lowArc_congr _ _ hlen hj _ _
      | exact highArc_congr _ _ hlen hj _ _
      | rfl

/-- The picture with the vertex present inside the box of its sheet. -/
theorem restrict_picture_vertex (v : Vertex) {S : Set Vertex} (hv : v ∈ S) :
    (B.picture (.cutAll endPoint S)).restrict (P.sheet v '' vertexBox (P.degree v)) =
      ((stepPicture (sheetStrand ((P.ends v).map B.portBox))
        (sheetSquare ((P.ends v).map B.portBox) ⟨_, _, B.high v⟩ ⟨_, _, B.lowBox v⟩)).restrict
          (vertexBox (P.degree v))).map (P.sheet v) := by
  rw [B.picture_cutAll, ← restrict_layoutPicture_image (P.isPositiveEmbedding_sheet v).1.injective
    (vertexBox (P.degree v))]
  have hlen : ((P.ends v).map B.portBox).length = P.degree v := by simp [ProbeCharts.ends]
  have hidx : ∀ a, endPoint a = v →
      ∃ j : Fin ((P.ends v).map B.portBox).length, (j : ℕ) = P.index a := fun a ha => by
    refine ⟨⟨P.index a, ?_⟩, rfl⟩
    rw [hlen, ← ha]
    exact (P.index a).isLt
  have hend : ∀ j : Fin ((P.ends v).map B.portBox).length,
      ∃ a, endPoint a = v ∧ (j : ℕ) = P.index a := fun j =>
    ⟨(P.portAt v (j.cast hlen)).1, (P.portAt v _).2, (P.index_portAt v (j.cast hlen)).symm⟩
  refine restrict_layoutPicture_eq ?_ ?_ ?_ ?_
  · rintro ⟨i, hi⟩ y hy ⟨z, -, hz⟩
    have hiv : i.vertex endPoint = v := (P.sheet_inj hz).1.symm
    show ∃ j, P.sheet v = P.sheet (i.vertex endPoint) ∧ _
    rw [hiv]
    rcases i with ⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩
    · obtain ⟨j, hj⟩ := hidx a hiv
      obtain ⟨⟨e0, e1, -, -⟩, -⟩ := B.sheetStrand_eq hiv hj
      cases l
      · exact ⟨(j, 1), rfl, by simp only [e1]; exact ⟨rfl, rfl, hy, rfl, rfl⟩⟩
      · exact ⟨(j, 0), rfl, by simp only [e0]; exact ⟨rfl, rfl, hy, rfl, rfl⟩⟩
    · exact absurd rfl ((ProbeMode.hasStrand_cutAll.1 hi).2 e k)
    · obtain ⟨j, hj⟩ := hidx a hiv
      obtain ⟨⟨-, -, e2, e3⟩, -⟩ := B.sheetStrand_eq hiv hj
      fin_cases k
      · exact ⟨(j, 2), rfl, by simp only [e2]; exact ⟨rfl, rfl, hy, rfl, rfl⟩⟩
      · exact ⟨(j, 3), rfl, by simp only [e3]; exact ⟨rfl, rfl, hy, rfl, rfl⟩⟩
  · rintro ⟨j, k⟩ y hy -
    obtain ⟨a, ha, hj⟩ := hend j
    obtain ⟨⟨e0, e1, e2, e3⟩, -⟩ := B.sheetStrand_eq ha hj
    have hS : ∀ i : ProbeStrand Edge, i.vertex endPoint = v → (∀ e k, i ≠ .loop e k) →
        sheetStrand ((P.ends v).map B.portBox) (j, k) = B.sheetPiece i →
        ∃ i' : {i // (ProbeMode.cutAll endPoint S).HasStrand i},
          P.sheet (i'.1.vertex endPoint) = P.sheet v ∧
          (B.sheetPiece i'.1).tip = (sheetStrand ((P.ends v).map B.portBox) (j, k)).tip ∧
          (B.sheetPiece i'.1).width = (sheetStrand ((P.ends v).map B.portBox) (j, k)).width ∧
          y ∈ Icc (B.sheetPiece i'.1).lo (B.sheetPiece i'.1).hi ∧
          (B.sheetPiece i'.1).point y = (sheetStrand ((P.ends v).map B.portBox) (j, k)).point y ∧
          (B.sheetPiece i'.1).slope y =
            (sheetStrand ((P.ends v).map B.portBox) (j, k)).slope y := fun i h1 h2 h3 =>
      ⟨⟨i, ProbeMode.hasStrand_cutAll.2 ⟨h1 ▸ hv, h2⟩⟩, by rw [h1], by
        rw [h3] at hy ⊢; exact ⟨rfl, rfl, hy, rfl, rfl⟩⟩
    fin_cases k
    exacts [hS (.arc a true) ha (by simp) e0, hS (.arc a false) ha (by simp) e1,
      hS (.cut a 0) ha (by simp) e2, hS (.cut a 1) ha (by simp) e3]
  · rintro ⟨c, hc⟩ ⟨p, z, -, hz⟩
    have hcv : c.vertex endPoint = v := (P.sheet_inj hz).1.symm
    show ∃ c', _ ∧ ∀ p : Icc (0 : ℝ × ℝ) 1, P.sheet v _ = P.sheet (c.vertex endPoint) _
    rw [hcv]
    rcases c with ⟨w, l⟩ | ⟨a, t⟩ | ⟨e, k⟩ | a
    · obtain rfl : w = v := hcv
      refine ⟨.inl l, ?_⟩
      have hn : ((P.ends w).map B.portBox).length = P.degree w := hlen
      cases l <;> simp [sheetSquare, sheetBox, square, hn, lowSquare, highSquare, rectangle,
        FlatSquare.map]
    · obtain ⟨j, hj⟩ := hidx a hcv
      obtain ⟨-, h⟩ := B.sheetStrand_eq hcv hj
      cases t
      · exact ⟨.inr (j, 1), congrArg FlatSquare.label (h _ _).2.1, fun p => by rw [(h _ _).2.1]⟩
      · exact ⟨.inr (j, 0), congrArg FlatSquare.label (h _ _).1, fun p => by rw [(h _ _).1]⟩
    · exact absurd rfl ((ProbeMode.hasSquare_cutAll.1 hc).2 e k)
    · obtain ⟨j, hj⟩ := hidx a hcv
      obtain ⟨-, h⟩ := B.sheetStrand_eq hcv hj
      exact ⟨.inr (j, 2), congrArg FlatSquare.label (h _ _).2.2, fun p => by rw [(h _ _).2.2]⟩
  · rintro (l | ⟨j, k⟩) -
    · refine ⟨⟨.frame v l, hv⟩, ?_⟩
      cases l <;> simp [sheetSquare, sheetBox, square, hlen, lowSquare, highSquare, rectangle,
        FlatSquare.map, ProbeSquare.vertex]
    · obtain ⟨a, ha, hj⟩ := hend j
      obtain ⟨-, h⟩ := B.sheetStrand_eq ha hj
      obtain ⟨e0, e1, e2⟩ := h ⟨_, _, B.high v⟩ ⟨_, _, B.lowBox v⟩
      have hQ : ∀ c : ProbeSquare Vertex Edge, c.vertex endPoint = v → (∀ e k, c ≠ .loop e k) →
          sheetSquare ((P.ends v).map B.portBox) ⟨_, _, B.high v⟩ ⟨_, _, B.lowBox v⟩
            (.inr (j, k)) = B.sheetBox c →
          ∃ c' : {c // (ProbeMode.cutAll endPoint S).HasSquare c},
            (B.sheetBox c'.1).label = (sheetSquare ((P.ends v).map B.portBox) ⟨_, _, B.high v⟩
              ⟨_, _, B.lowBox v⟩ (.inr (j, k))).label ∧
            ∀ p : Icc (0 : ℝ × ℝ) 1, P.sheet (c'.1.vertex endPoint) ((B.sheetBox c'.1).map p) =
              P.sheet v ((sheetSquare ((P.ends v).map B.portBox) ⟨_, _, B.high v⟩
                ⟨_, _, B.lowBox v⟩ (.inr (j, k))).map p) := fun c h1 h2 h3 =>
        ⟨⟨c, ProbeMode.hasSquare_cutAll.2 ⟨h1 ▸ hv, h2⟩⟩, by
          show (B.sheetBox c).label = _ ∧ ∀ p : Icc (0 : ℝ × ℝ) 1,
            P.sheet (c.vertex endPoint) _ = _
          rw [h3]; exact ⟨rfl, fun _ => congrFun (congrArg P.sheet h1) _⟩⟩
      fin_cases k
      exacts [hQ (.port a true) ha (by simp) e0, hQ (.port a false) ha (by simp) e1,
        hQ (.close a) ha (by simp) e2]

/-- The pieces drawn in the sheet of a vertex lie in its box. -/
theorem points_sheet_subset (v : Vertex) :
    (stepPicture (sheetStrand ((P.ends v).map B.portBox))
        (sheetSquare ((P.ends v).map B.portBox) ⟨_, _, B.high v⟩ ⟨_, _, B.lowBox v⟩) :
      SpacePicture κ Coupon).points ⊆ vertexBox (P.degree v) := by
  have hlen : ((P.ends v).map B.portBox).length = P.degree v := by simp [ProbeCharts.ends]
  have hend : ∀ j : Fin ((P.ends v).map B.portBox).length,
      ∃ a, endPoint a = v ∧ (j : ℕ) = P.index a := fun j =>
    ⟨(P.portAt v (j.cast hlen)).1, (P.portAt v _).2, (P.index_portAt v (j.cast hlen)).symm⟩
  intro z hz
  rcases (mem_points_stepPicture _ _).1 hz with ⟨⟨j, k⟩, y, hy, rfl⟩ | ⟨l | ⟨j, k⟩, p, rfl⟩
  · obtain ⟨a, ha, hj⟩ := hend j
    obtain ⟨⟨e0, e1, e2, e3⟩, -⟩ := B.sheetStrand_eq ha hj
    have hS : ∀ i : ProbeStrand Edge, i.vertex endPoint = v → (∀ e k, i ≠ .loop e k) →
        sheetStrand ((P.ends v).map B.portBox) (j, k) = B.sheetPiece i →
        (sheetStrand ((P.ends v).map B.portBox) (j, k)).point y ∈ vertexBox (P.degree v) :=
      fun i h1 h2 h3 => by
        rw [h3] at hy ⊢
        exact h1 ▸ B.sheetPiece_mem h2 hy
    fin_cases k
    exacts [hS (.arc a true) ha (by simp) e0, hS (.arc a false) ha (by simp) e1,
      hS (.cut a 0) ha (by simp) e2, hS (.cut a 1) ha (by simp) e3]
  · have h := B.sheetBox_mem (c := .frame v l) (by simp) p.2
    cases l <;> simpa [sheetSquare, sheetBox, square, hlen, lowSquare, highSquare, rectangle,
      FlatSquare.map, ProbeSquare.vertex] using h
  · obtain ⟨a, ha, hj⟩ := hend j
    obtain ⟨-, h⟩ := B.sheetStrand_eq ha hj
    obtain ⟨e0, e1, e2⟩ := h ⟨_, _, B.high v⟩ ⟨_, _, B.lowBox v⟩
    have hQ : ∀ c : ProbeSquare Vertex Edge, c.vertex endPoint = v → (∀ e k, c ≠ .loop e k) →
        sheetSquare ((P.ends v).map B.portBox) ⟨_, _, B.high v⟩ ⟨_, _, B.lowBox v⟩ (.inr (j, k)) =
          B.sheetBox c →
        (sheetSquare ((P.ends v).map B.portBox) ⟨_, _, B.high v⟩ ⟨_, _, B.lowBox v⟩
          (.inr (j, k))).map p ∈ vertexBox (P.degree v) := fun c h1 h2 h3 => by
      rw [h3]
      exact h1 ▸ B.sheetBox_mem h2 p.2
    fin_cases k
    exacts [hQ (.port a true) ha (by simp) e0, hQ (.port a false) ha (by simp) e1,
      hQ (.close a) ha (by simp) e2]

/-- The picture without the vertex is empty inside the box of its sheet. -/
theorem restrict_picture_absent {v : Vertex} {S : Set Vertex} (hv : v ∉ S) :
    (B.picture (.cutAll endPoint S)).restrict (P.sheet v '' vertexBox (P.degree v)) = (∅, ∅) := by
  rw [B.picture_cutAll]
  refine Eq.trans (restrict_layoutPicture_eq (χ₂ := fun i : Empty => i.elim)
    (S₂ := fun i : Empty => i.elim) (χ₂' := fun i : Empty => i.elim)
    (Q₂ := fun i : Empty => i.elim) ?_ (fun i => i.elim) ?_ fun i => i.elim) ?_
  · rintro ⟨i, hi⟩ y hy ⟨z, -, hz⟩
    exact absurd ((P.sheet_inj hz).1 ▸ (ProbeMode.hasStrand_cutAll.1 hi).1) hv
  · rintro ⟨c, hc⟩ ⟨p, z, -, hz⟩
    exact absurd ((P.sheet_inj hz).1 ▸ (ProbeMode.hasSquare_cutAll.1 hc).1) hv
  · ext <;> simp [layoutPicture, RibbonPicture.restrict, RibbonPicture.ribbons,
      RibbonPicture.coupons]

/-- Outside the box of a sheet the presence of its vertex does not matter. -/
theorem restrict_picture_vertex_compl (v : Vertex) (S : Set Vertex) :
    (B.picture (.cutAll endPoint (insert v S))).restrict (P.sheet v '' vertexBox (P.degree v))ᶜ =
      (B.picture (.cutAll endPoint S)).restrict (P.sheet v '' vertexBox (P.degree v))ᶜ := by
  rw [B.picture_cutAll, B.picture_cutAll]
  refine restrict_layoutPicture_eq ?_ ?_ ?_ ?_
  · rintro ⟨i, hi⟩ y hy hU
    obtain ⟨h1, h2⟩ := ProbeMode.hasStrand_cutAll.1 hi
    rcases h1 with h1 | h1
    · exact absurd (mem_image_of_mem _ (h1 ▸ B.sheetPiece_mem h2 hy)) (h1 ▸ hU)
    · exact ⟨⟨i, ProbeMode.hasStrand_cutAll.2 ⟨h1, h2⟩⟩, rfl, rfl, rfl, hy, rfl, rfl⟩
  · rintro ⟨i, hi⟩ y hy -
    obtain ⟨h1, h2⟩ := ProbeMode.hasStrand_cutAll.1 hi
    exact ⟨⟨i, ProbeMode.hasStrand_cutAll.2 ⟨mem_insert_of_mem v h1, h2⟩⟩, rfl, rfl, rfl, hy,
      rfl, rfl⟩
  · rintro ⟨c, hc⟩ ⟨p, hU⟩
    obtain ⟨h1, h2⟩ := ProbeMode.hasSquare_cutAll.1 hc
    rcases h1 with h1 | h1
    · exact absurd (mem_image_of_mem _ (h1 ▸ B.sheetBox_mem h2 p.2)) (h1 ▸ hU)
    · exact ⟨⟨c, ProbeMode.hasSquare_cutAll.2 ⟨h1, h2⟩⟩, rfl, fun _ => rfl⟩
  · rintro ⟨c, hc⟩ -
    obtain ⟨h1, h2⟩ := ProbeMode.hasSquare_cutAll.1 hc
    exact ⟨⟨c, ProbeMode.hasSquare_cutAll.2 ⟨mem_insert_of_mem v h1, h2⟩⟩, rfl, fun _ => rfl⟩

end ProbeBoxes

section Agrees

variable [Finite Vertex] [Finite Edge] {R : Type*} [CommRing R] {V : Type u} [Category.{v} V]
  [MonoidalCategory V] [RightRigidCategory V] (B : ProbeBoxes P V (CouponColour V))
  {K : RibbonPicture V (CouponColour V) I N} {P' : SpacePicture V (CouponColour V)}

/-- The graph with all edges cut in a relation in the box of a vertex. -/
theorem ProbeBoxes.graphAgreesWith_vertex (v : Vertex) {S : Set Vertex}
    (hK : (B.picture (.cutAll endPoint S)).restrict (P.sheet v '' vertexBox (P.degree v))ᶜ = K)
    (hP : (B.picture (.cutAll endPoint S)).restrict (P.sheet v '' vertexBox (P.degree v)) =
      P'.map (P.sheet v ∘ axisAffine (vertexScale (P.degree v)) (vertexCentre (P.degree v))))
    (htr : ∀ d ∈ P'.ribbons, |d.framed.proj 1| = 1 → coord 1 d.direction ≠ 0) :
    GraphAgreesWith (P.sheet v ∘ axisAffine (vertexScale (P.degree v)) (vertexCentre (P.degree v)))
      K P' (B.graph (.cutAll endPoint S)) := by
  have h : P.sheet v ∘ axisAffine (vertexScale (P.degree v)) (vertexCentre (P.degree v)) ''
      closedBox = P.sheet v '' vertexBox (P.degree v) := by
    rw [image_comp, image_axisAffine_vertexScale]
  set m := ProbeMode.cutAll endPoint S with hm
  have hpic : (layoutPicture (m.layout B).strandChart (m.layout B).strand (m.layout B).squareChart
      (m.layout B).square : RibbonPicture V (CouponColour V) I N) = B.picture m :=
    StepLayout.layoutPicture_ofPlaces (m.bijective_place B)
  refine StepLayout.graphAgreesWith_graph (m.isLaidOut_layout B) (fun c p q => ?_)
    (by rw [hpic, h]; exact hK) (by rw [hpic, h]; exact hP) htr
  rw [h]
  have key : ∀ c : {c // m.HasSquare c}, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      P.squareChart c.1 ((B.square c.1).map p) =
        P.sheet (c.1.vertex endPoint) ((B.sheetBox c.1).map p) := by
    intro c p hp
    rcases c with ⟨⟨w, l⟩ | ⟨a, _ | _⟩ | ⟨e, k⟩ | a, hc⟩
    · rfl
    · exact band_portSquare a 1 (B.portBox a).passLabel hp
    · exact band_portSquare a 0 (B.portBox a).turnLabel hp
    · exact absurd rfl ((ProbeMode.hasSquare_cutAll.1 hc).2 e k)
    · exact band_portSquare a 2 (B.portBox a).bandLabel hp
  intro hmem
  simp only [ProbeMode.layout, StepLayout.ofPlaces] at hmem ⊢
  rw [key _ _ p.2] at hmem
  rw [key _ _ q.2]
  obtain ⟨z, hz, he⟩ := hmem
  obtain ⟨rfl, -⟩ := P.sheet_inj he
  exact mem_image_of_mem _ (B.sheetBox_mem (ProbeMode.hasSquare_cutAll.1
    ((Finite.equivFin {c // m.HasSquare c}).symm c).2).2 q.2)

end Agrees

end Canon.Skein

end
