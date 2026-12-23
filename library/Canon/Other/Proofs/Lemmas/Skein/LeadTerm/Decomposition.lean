import Canon.Other.Proofs.Lemmas.Skein.BandModel.Rules
import Canon.Other.Proofs.Lemmas.Skein.BandModel.StateCurves
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.ParallelCopies
import Canon.Other.Proofs.Lemmas.Skein.Diagram.OfCurves
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.ColourProduct
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.ConnectedParts

/-!
# Crossingless diagrams of a band graph as families of curves

A crossingless diagram without turns in connected parts lies over disjoint simple closed curves,
one for each part. Whenever the skeins of the diagrams of the band graph obey the rules of the
chord calculus, the skein of its colour is, up to a unit, `-(A² + A⁻²)` for each curve that bounds
a disc times the monomial of the classes of the others. In one model over a field in which this
number is not zero and distinct multicurves are independent, the colour therefore determines these
classes.

## Main definitions

* `Canon.Skein.BandModel.IsColourModel`
* `Canon.Skein.BandModel.BandData.Decomposition`
* `Canon.Skein.BandModel.colourExponent`

## Main results

* `Canon.Skein.BandModel.BandData.Decomposition.exists_colourVal_eq_smul`
* `Canon.Skein.BandModel.BandData.Decomposition.colourExponent_colour`
* `Canon.Skein.BandModel.BandData.Decomposition.exists_copies`
-/

noncomputable section

open Canon.ChordCalculus
open scoped Manifold ContDiff
open Finsupp (single)

namespace Canon.ChordCalculus

/-- The ends of a juxtaposition of several lists of chords are those of the lists. -/
lemma ends_flatten {α : Type*} (L : List (List (α × α))) :
    ends L.flatten = (L.map ends).flatten := by
  induction L with
  | nil => rfl
  | cons k L ih => simp [ih]

end Canon.ChordCalculus

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] {G : BandData F}

/-- Rules of the chord calculus that are the skeins of the diagrams of a band graph, which span,
for coefficients with independent multicurves. -/
structure IsColourModel [FiniteDimensional ℝ E] [T2Space F] (o : ManifoldOrientation I F)
    (G : BandData F) (R : Type*) [CommRing R] (A : Rˣ)
    (C : Rules (Fin G.numEdges) R (SkeinAlgebra o R A)) : Prop where
  pos_eq : C.pos = G.sidePos
  disc_eq : C.disc = G.sideDisc
  val_eq : C.val = diagramSkein o R A G
  span_eq_top : Submodule.span R (diagramSkein o R A G '' {l | IsState G.sideDisc l}) = ⊤
  linearIndependent : LinearIndependent R fun q : Multicurve I F =>
    SkeinAlgebra.mk o R A (Quot.out q).flatLift

variable (I) in
/-- A crossingless diagram without turns in connected parts, with the curves under them in an
admissible layout. -/
structure BandData.Decomposition (G : BandData F) where
  /-- The number of parts. -/
  numParts : ℕ
  /-- The parts. -/
  part : Fin numParts → List (Port (Fin G.numEdges) × Port (Fin G.numEdges))
  /-- The curve under each part. -/
  curve : Fin numParts → SimpleClosedCurve I F
  /-- The layout. -/
  layout : Layout (Fin G.numEdges)
  isState_part : ∀ i, IsState G.sideDisc (part i)
  isConnected_part : ∀ i, IsConnected G.sideDisc (part i)
  isState : IsState G.sideDisc (List.ofFn part).flatten
  isCrossingless : IsCrossingless G.sidePos (List.ofFn part).flatten
  not_hasTurn : ¬HasTurn (List.ofFn part).flatten
  isAdmissible : G.IsAdmissible layout (List.ofFn part).flatten
  range_curve : ∀ i, (curve i).range = G.shadow I layout (part i)

namespace BandData.Decomposition

variable (D : G.Decomposition I)

/-- The colour of a decomposed diagram. -/
def colour : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ :=
  ∑ i, ChordCalculus.colour G.sidePos (D.part i)

open Classical in
/-- The number of curves of each isotopy class that bound no disc. -/
def exponent : SimpleClosedCurve.IsotopyClass I F →₀ ℕ :=
  ∑ i, if (D.curve i).BoundsDisc then 0 else single (Quot.mk _ (D.curve i)) 1

open Classical in
/-- The number of curves that bound a disc. -/
def trivialCount : ℕ := ∑ i, if (D.curve i).BoundsDisc then 1 else 0

omit [IsManifold I ∞ F] in
/-- The colour of the whole diagram is the sum of those of the parts. -/
lemma colour_flatten : ChordCalculus.colour G.sidePos (List.ofFn D.part).flatten = D.colour := by
  rw [ChordCalculus.colour_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

omit [IsManifold I ∞ F] in
/-- The chords of a part are chords of the diagram. -/
lemma mem_flatten {i : Fin D.numParts} {c : Port (Fin G.numEdges) × Port (Fin G.numEdges)}
    (hc : c ∈ D.part i) : c ∈ (List.ofFn D.part).flatten :=
  List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hc⟩

omit [IsManifold I ∞ F] in
/-- A part has no crossing. -/
lemma isCrossingless_part (i : Fin D.numParts) : IsCrossingless G.sidePos (D.part i) :=
  fun x hx y hy => D.isCrossingless x (D.mem_flatten hx) y (D.mem_flatten hy)

omit [IsManifold I ∞ F] in
/-- A part has no turn. -/
lemma not_hasTurn_part (i : Fin D.numParts) : ¬HasTurn (D.part i) :=
  fun ⟨c, hc, e⟩ => D.not_hasTurn ⟨c, D.mem_flatten hc, e⟩

omit [IsManifold I ∞ F] in
/-- Distinct parts have no common end. -/
lemma ends_disjoint : Pairwise fun i j => List.Disjoint (ends (D.part i)) (ends (D.part j)) := by
  have h := D.isState.nodup
  rw [ends_flatten] at h
  have hp := (List.nodup_flatten.1 h).2
  rw [List.map_ofFn, List.pairwise_ofFn] at hp
  intro i j hij
  rcases hij.lt_or_gt with h | h
  · exact hp h
  · exact (hp h).symm

section Restrict

variable {m : ℕ} (e : Fin m → Fin D.numParts) (he : Function.Injective e)

omit [IsManifold I ∞ F] in
/-- A family of distinct parts is a diagram. -/
lemma isState_restrict (he : Function.Injective e) :
    IsState G.sideDisc (List.ofFn fun j => D.part (e j)).flatten := by
  refine isState_flatten (fun k hk => ?_) ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hk
    exact D.isState_part _
  rw [ends_flatten]
  refine List.nodup_flatten.2 ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hk'
    exact (D.isState_part _).nodup
  · rw [List.map_ofFn, List.pairwise_ofFn]
    exact fun i j hij => D.ends_disjoint (he.ne hij.ne)

/-- Some of the parts, with the same layout and curves. -/
def restrict : G.Decomposition I where
  numParts := m
  part j := D.part (e j)
  curve j := D.curve (e j)
  layout := D.layout
  isState_part j := D.isState_part _
  isConnected_part j := D.isConnected_part _
  isState := D.isState_restrict e he
  isCrossingless x hx y hy := by
    simp only [List.mem_flatten, List.mem_ofFn] at hx hy
    obtain ⟨_, ⟨i, rfl⟩, hx⟩ := hx
    obtain ⟨_, ⟨j, rfl⟩, hy⟩ := hy
    exact D.isCrossingless x (D.mem_flatten hx) y (D.mem_flatten hy)
  not_hasTurn := fun ⟨c, hc, h⟩ => by
    simp only [List.mem_flatten, List.mem_ofFn] at hc
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := hc
    exact D.not_hasTurn ⟨c, D.mem_flatten hc, h⟩
  isAdmissible := D.isAdmissible.of_subset D.isCrossingless fun c hc => by
    simp only [List.mem_flatten, List.mem_ofFn] at hc
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := hc
    exact D.mem_flatten hc
  range_curve j := D.range_curve _

end Restrict

omit [IsManifold I ∞ F] in
/-- The colour of a part is not zero. -/
lemma colour_part_ne_zero (i : Fin D.numParts) : ChordCalculus.colour G.sidePos (D.part i) ≠ 0 := by
  intro h
  have hlen := (D.isState_part i).length_eq_sum_colour (pos := G.sidePos)
  rw [h] at hlen
  exact (D.isConnected_part i).1 (List.eq_nil_of_length_eq_zero (by simpa using hlen))

variable [FiniteDimensional ℝ E] [T2Space F] {o : ManifoldOrientation I F} (hG : IsBandGraph o G)
include hG

omit [T2Space F] in
/-- The colour of a decomposed diagram is a colour. -/
lemma colour_mem : D.colour ∈ colours hG.sidePos_injective G.sideDisc :=
  D.colour_flatten ▸ D.isState.colour_mem_colours hG.sidePos_injective D.not_hasTurn

omit [T2Space F] in
/-- The colour of a part is a colour. -/
lemma colour_part_mem (i : Fin D.numParts) :
    ChordCalculus.colour G.sidePos (D.part i) ∈ colours hG.sidePos_injective G.sideDisc :=
  (D.isState_part i).colour_mem_colours hG.sidePos_injective (D.not_hasTurn_part i)

omit [T2Space F] in
/-- The curves are disjoint. -/
lemma disjoint_curve : Pairwise fun i j => Disjoint (D.curve i).range (D.curve j).range := by
  intro i j hij
  show Disjoint _ _
  rw [D.range_curve, D.range_curve]
  exact disjoint_shadow hG D.isAdmissible D.isState D.isCrossingless (D.isState_part i)
    (fun c hc => D.mem_flatten hc) (D.isState_part j) (fun c hc => D.mem_flatten hc)
    fun p hp hp' => D.ends_disjoint hij hp hp'

omit [T2Space F] in
/-- The exponent is that of a simple diagram. -/
lemma exponent_mem_range : D.exponent ∈ Set.range (SimpleDiagram.exponent (I := I) (F := F)) :=
  ⟨SimpleDiagram.ofCurves D.curve (D.disjoint_curve hG),
    SimpleDiagram.exponent_ofCurves D.curve _⟩

variable {R : Type*} [CommRing R] {A : Rˣ} {C : Rules (Fin G.numEdges) R (SkeinAlgebra o R A)}
  (hC : IsColourModel o G R A C)
include hC

/-- The skein of a part is that of the flat lift of its curve. -/
lemma val_part (i : Fin D.numParts) :
    C.val (D.part i) = SkeinAlgebra.mk o R A (D.curve i).flatLift := by
  rw [hC.val_eq]
  exact diagramSkein_eq_of_range_eq_shadow hG
    (D.isAdmissible.of_subset D.isCrossingless fun c hc => D.mem_flatten hc) (D.isState_part i)
    (D.isConnected_part i) (D.isCrossingless_part i) (D.range_curve i) R A

/-- The skein of the colour is, up to a unit, `-(A² + A⁻²)` for each curve that bounds a disc times
the monomial of the others. -/
theorem exists_colourVal_eq_smul (hE : Module.finrank ℝ E = 2) :
    ∃ u : Rˣ, C.colourVal D.colour =
      ((u : R) * (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ D.trivialCount) •
        SkeinAlgebra.monomial o R A D.exponent := by
  have hs : IsState C.disc (List.ofFn D.part).flatten := hC.disc_eq ▸ D.isState
  obtain ⟨u, hu⟩ := C.unitMultiple_val_flatten
    (fun k hk => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hk
      exact hC.disc_eq ▸ D.isState_part i) hs
  obtain ⟨v, hv⟩ := C.unitMultiple_colourVal hs (hC.pos_eq ▸ D.isCrossingless) D.not_hasTurn
  obtain ⟨w, hw⟩ := SimpleDiagram.exists_prod_flatLift_eq_smul hE o R A D.curve
    (D.disjoint_curve hG)
  rw [← SkeinAlgebra.monomial_exponent, SimpleDiagram.exponent_ofCurves] at hw
  rw [List.map_ofFn, show C.val ∘ D.part =
    fun i => SkeinAlgebra.mk o R A (D.curve i).flatLift from funext (D.val_part hG hC), hw,
    hv, hC.pos_eq, D.colour_flatten] at hu
  refine ⟨v⁻¹ * u * w, ?_⟩
  have := congrArg (fun x => (↑v⁻¹ : R) • x) hu
  simp only [smul_smul, Units.inv_mul, one_smul] at this
  rw [this, Units.val_mul, Units.val_mul]
  congr 1
  unfold trivialCount
  ring

end BandData.Decomposition

variable [FiniteDimensional ℝ E] [T2Space F] {o : ManifoldOrientation I F}

/-- Connected parts of a crossingless diagram lie over simple closed curves in its layout by
ranks. -/
theorem exists_curves_eq_shadow (hG : IsBandGraph o G) {n : ℕ}
    (P : Fin n → List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
    (hP : ∀ i, IsState G.sideDisc (P i) ∧ IsConnected G.sideDisc (P i))
    (hs : IsState G.sideDisc (List.ofFn P).flatten)
    (hc : IsCrossingless G.sidePos (List.ofFn P).flatten) :
    ∃ γ : Fin n → SimpleClosedCurve I F, ∀ i,
      (γ i).range = G.shadow I (G.rankLayout (List.ofFn P).flatten) (P i) := by
  have h := fun i => exists_range_eq_shadow (I := I) hG
      ((hG.isAdmissible_rankLayout hs).of_subset hc fun c hc' =>
    List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hc'⟩) (hP i).1 (hP i).2
    fun x hx y hy => hc x (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hx⟩) y
      (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hy⟩)
  exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

/-- Every colour is the colour of a decomposition. -/
theorem exists_decomposition_colour_eq (hG : IsBandGraph o G)
    {c : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ}
    (hc : c ∈ colours hG.sidePos_injective G.sideDisc) :
    ∃ D : G.Decomposition I, D.colour = c := by
  obtain ⟨hs, hcl, ht, hcol⟩ :=
    colourState_spec hG.sidePos_injective (fun _ _ => G.sideDisc_mono) hc
  obtain ⟨L, hL, hp⟩ := hs.exists_isConnected_parts
  have e : List.ofFn L.get = L := List.ofFn_get L
  have hs' : IsState G.sideDisc (List.ofFn L.get).flatten := e.symm ▸ hs.perm hp.symm
  have hc' : IsCrossingless G.sidePos (List.ofFn L.get).flatten := fun x hx y hy => by
    rw [e] at hx hy
    exact hcl x (hp.mem_iff.1 hx) y (hp.mem_iff.1 hy)
  have ht' : ¬HasTurn (List.ofFn L.get).flatten := fun ⟨x, hx, h⟩ => by
    rw [e] at hx
    exact ht ⟨x, hp.mem_iff.1 hx, h⟩
  have hP : ∀ i, IsState G.sideDisc (L.get i) ∧ IsConnected G.sideDisc (L.get i) :=
    fun i => hL _ (List.get_mem L i)
  obtain ⟨γ, hγ⟩ := exists_curves_eq_shadow hG L.get hP hs' hc'
  refine ⟨⟨L.length, L.get, γ, _, fun i => (hP i).1, fun i => (hP i).2, hs', hc', ht',
    hG.isAdmissible_rankLayout hs', hγ⟩, ?_⟩
  rw [← BandData.Decomposition.colour_flatten, ← hcol, ← ChordCalculus.colour_perm _ hp]
  exact congrArg (fun l => ChordCalculus.colour G.sidePos l.flatten) e

open Classical in
/-- The isotopy classes, with multiplicities, of the curves of a colour that bound no disc. -/
def colourExponent (hG : IsBandGraph o G)
    (c : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ) :
    SimpleClosedCurve.IsotopyClass I F →₀ ℕ :=
  if h : c ∈ colours hG.sidePos_injective G.sideDisc then
    (exists_decomposition_colour_eq hG h).choose.exponent
  else 0

/-- The exponent of a colour is that of a simple diagram. -/
theorem colourExponent_mem_range (hG : IsBandGraph o G)
    (c : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ) :
    colourExponent hG c ∈ Set.range (SimpleDiagram.exponent (I := I) (F := F)) := by
  unfold colourExponent
  split_ifs with h
  · exact (exists_decomposition_colour_eq hG h).choose.exponent_mem_range hG
  · exact ⟨SimpleDiagram.empty I F, by simp [SimpleDiagram.exponent, SimpleDiagram.empty]⟩

namespace BandData.Decomposition

variable {hG : IsBandGraph o G} (hE : Module.finrank ℝ E = 2) {k : Type*} [Field k] {a : kˣ}
  {C₀ : Rules (Fin G.numEdges) k (SkeinAlgebra o k a)} (hC₀ : IsColourModel o G k a C₀)
  (ha : (a : k) ^ 2 + (↑a⁻¹ : k) ^ 2 ≠ 0)
include hE hC₀ ha

/-- Decompositions with the same colour have the same exponent. -/
theorem exponent_eq_of_colour_eq (D D' : G.Decomposition I) (h : D.colour = D'.colour)
    (hG : IsBandGraph o G) : D.exponent = D'.exponent := by
  obtain ⟨u, hu⟩ := D.exists_colourVal_eq_smul hG hC₀ hE
  obtain ⟨v, hv⟩ := D'.exists_colourVal_eq_smul hG hC₀ hE
  by_contra hne
  have hli := SkeinAlgebra.linearIndepOn_monomial o k a hC₀.linearIndependent
  rw [h, hv] at hu
  have := ((LinearIndepOn.pair_iff _ hne).1 (hli.mono (Set.pair_subset
    (D.exponent_mem_range hG) (D'.exponent_mem_range hG)))
    (-((u : k) * (-((a : k) ^ 2 + (↑a⁻¹ : k) ^ 2)) ^ D.trivialCount)) _
    (by rw [hu, neg_smul, neg_add_cancel])).1
  exact mul_ne_zero u.ne_zero (pow_ne_zero _ (neg_ne_zero.2 ha)) (neg_eq_zero.1 this)

variable (hG)
include hG

/-- The exponent of the colour of a decomposition is its exponent. -/
theorem colourExponent_colour (D : G.Decomposition I) :
    colourExponent hG D.colour = D.exponent := by
  rw [colourExponent, dif_pos (D.colour_mem hG)]
  exact exponent_eq_of_colour_eq hE hC₀ ha _ _
    (exists_decomposition_colour_eq hG (D.colour_mem hG)).choose_spec hG

open Classical in
/-- The exponent of the colour of a part. -/
theorem colourExponent_colour_part (D : G.Decomposition I) (i : Fin D.numParts) :
    colourExponent hG (ChordCalculus.colour G.sidePos (D.part i)) =
      if (D.curve i).BoundsDisc then 0 else single (Quot.mk _ (D.curve i)) 1 := by
  have h := colourExponent_colour hG hE hC₀ ha
    (D.restrict (fun _ : Fin 1 => i) (Function.injective_of_subsingleton _))
  rw [colour, exponent] at h
  erw [Fin.sum_univ_one, Fin.sum_univ_one] at h
  exact h

/-- The exponent of a decomposition is the sum of those of the colours of its parts. -/
theorem exponent_eq_sum (D : G.Decomposition I) :
    D.exponent = ∑ i, colourExponent hG (ChordCalculus.colour G.sidePos (D.part i)) :=
  Finset.sum_congr rfl fun i _ => (colourExponent_colour_part hG hE hC₀ ha D i).symm

/-- Parallel copies have the multiple of the colour and of the exponent. -/
theorem exists_copies (D : G.Decomposition I) (m : ℕ) :
    ∃ D' : G.Decomposition I, D'.colour = m • D.colour ∧ D'.exponent = m • D.exponent := by
  obtain ⟨f, hf, hs, hc⟩ :=
    D.isState.exists_parallel_copies hG.sidePos_injective D.isCrossingless m
  let P : Fin (m * D.numParts) → List (Port (Fin G.numEdges) × Port (Fin G.numEdges)) := fun j =>
    (D.part j.modNat).map (Prod.map (relabel (f j.divNat)) (relabel (f j.divNat)))
  have hflat : (List.ofFn P).flatten = (List.ofFn fun r => (List.ofFn D.part).flatten.map
      (Prod.map (relabel (f r)) (relabel (f r)))).flatten := by
    rw [List.ofFn_mul, List.flatten_flatten, List.map_ofFn]
    refine congrArg _ (congrArg _ (funext fun r => ?_))
    simp only [Function.comp_apply, List.map_flatten, List.map_ofFn]
    refine congrArg _ (congrArg _ (funext fun i => ?_))
    have h₁ : ∀ hlt, (⟨r * D.numParts + i, hlt⟩ : Fin (m * D.numParts)).divNat = r := fun _ =>
      Fin.ext (by simp [Fin.divNat, Nat.add_comm (r * D.numParts : ℕ),
        Nat.add_mul_div_right _ _ i.pos, Nat.div_eq_of_lt i.2])
    have h₂ : ∀ hlt, (⟨r * D.numParts + i, hlt⟩ : Fin (m * D.numParts)).modNat = i := fun _ =>
      Fin.ext (by simp [Fin.modNat, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2])
    simp [P, h₁, h₂]
  have hP : ∀ j, IsState G.sideDisc (P j) ∧ IsConnected G.sideDisc (P j) := fun j =>
    ⟨((D.isState_part j.modNat).map_relabel fun b => (hf j.divNat b).injective.injOn).1,
      (D.isConnected_part j.modNat).map_relabel fun b => (hf j.divNat b).injective⟩
  have hs' : IsState G.sideDisc (List.ofFn P).flatten := hflat ▸ hs
  have hc' : IsCrossingless G.sidePos (List.ofFn P).flatten := hflat ▸ hc
  have ht' : ¬HasTurn (List.ofFn P).flatten := by
    rintro ⟨x, hx, h⟩
    simp only [List.mem_flatten, List.mem_ofFn] at hx
    obtain ⟨_, ⟨j, rfl⟩, hx⟩ := hx
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hx
    exact D.not_hasTurn_part _ ⟨c, hcm, h⟩
  obtain ⟨γ, hγ⟩ := exists_curves_eq_shadow (I := I) hG P hP hs' hc'
  refine ⟨⟨_, P, γ, _, fun j => (hP j).1, fun j => (hP j).2, hs', hc', ht',
    hG.isAdmissible_rankLayout hs', hγ⟩, ?_, ?_⟩
  · simp only [colour, P, colour_map_relabel]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [Fin.modNat, finProdFinEquiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  · rw [exponent_eq_sum hG hE hC₀ ha, exponent_eq_sum hG hE hC₀ ha D]
    simp only [P, colour_map_relabel]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [Fin.modNat, finProdFinEquiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]

end BandData.Decomposition

end Canon.Skein.BandModel

end
