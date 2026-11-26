import Std

/-!
# Graffiti.pc #369 (Written on the Wall II, February 18, 2009)

A 29-vertex tree has total domination number 6, one modal degree, and
Havel–Hakimi first-zero step 6. The alleged lower bound is therefore 7.
-/

namespace Graffiti369

abbrev Adjacency (n : Nat) := Fin n → Fin n → Bool
abbrev VertexSet (n : Nat) := Fin n → Bool

def IsSimple {n : Nat} (adj : Adjacency n) : Prop :=
  (∀ v, adj v v = false) ∧ (∀ u v, adj u v = adj v u)

/-- Reachability by a finite walk, including the walk of length zero. -/
inductive Reachable {n : Nat} (adj : Adjacency n) (root : Fin n) : Fin n → Prop where
  | refl : Reachable adj root root
  | step {u v} : Reachable adj root u → adj u v = true → Reachable adj root v

/-- For a nonempty simple graph, connectivity is reachability from vertex 0. -/
def Connected {n : Nat} (adj : Adjacency n) : Prop :=
  ∃ root : Fin n, root.val = 0 ∧ ∀ v, Reachable adj root v

/-- Count each undirected edge once, with its smaller endpoint first. -/
def edgeCount {n : Nat} (adj : Adjacency n) : Nat :=
  ((List.finRange n).map fun u =>
    (List.finRange n).countP fun v => decide (u.val < v.val) && adj u v).sum

/-- The finite-tree characterization: connected, simple, and `n - 1` edges.
`Connected` also ensures the vertex set is nonempty. -/
def IsTree {n : Nat} (adj : Adjacency n) : Prop :=
  IsSimple adj ∧ Connected adj ∧ edgeCount adj = n - 1

def card {n : Nat} (D : VertexSet n) : Nat :=
  (List.finRange n).countP D

theorem card_mono {n : Nat} {D E : VertexSet n}
    (h : ∀ v, D v = true → E v = true) : card D ≤ card E :=
  List.countP_mono_left (fun v _ hv => h v hv)

/-- Definition 94: every vertex, including each member of `D`, has a
neighbor in `D`. In a simple graph a vertex cannot dominate itself. -/
def IsTotalDominatingSet {n : Nat} (adj : Adjacency n) (D : VertexSet n) : Prop :=
  ∀ v, ∃ u, D u = true ∧ adj u v = true

/-- The minimum is attained and is a lower bound for all total dominating sets. -/
def TotalDominationNumber {n : Nat} (adj : Adjacency n) (k : Nat) : Prop :=
  (∃ D, IsTotalDominatingSet adj D ∧ card D = k) ∧
  (∀ D, IsTotalDominatingSet adj D → k ≤ card D)

/-- The least attainable cardinality, or `none` when no total dominating set exists.
This specification is not evaluated to prove the counterexample. -/
noncomputable def totalDominationNumber {n : Nat} (adj : Adjacency n) : Option Nat :=
  (List.range (n + 1)).find? fun k =>
    @decide (∃ D, IsTotalDominatingSet adj D ∧ card D = k) (Classical.propDecidable _)

theorem totalDominationNumber_eq_some_iff {n : Nat} {adj : Adjacency n} {k : Nat} :
    totalDominationNumber adj = some k ↔ TotalDominationNumber adj k := by
  classical
  unfold totalDominationNumber
  rw [List.find?_range_eq_some]
  simp only [decide_eq_true_eq, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨attained, _, noSmaller⟩
    exact ⟨attained, fun D hD => Nat.le_of_not_gt fun hlt =>
      noSmaller (card D) hlt ⟨D, hD, rfl⟩⟩
  · rintro ⟨⟨D, hD, rfl⟩, lower⟩
    have hcard : card D ≤ n := by
      simpa [card] using (List.countP_le_length (p := D) (l := List.finRange n))
    exact ⟨⟨D, hD, rfl⟩, Nat.lt_succ_of_le hcard,
      fun _ hlt ⟨E, hE, hsize⟩ => Nat.not_lt_of_ge (lower E hE) (hsize ▸ hlt)⟩

def degree {n : Nat} (adj : Adjacency n) (v : Fin n) : Nat :=
  (List.finRange n).countP (adj v)

def degreeList {n : Nat} (adj : Adjacency n) : List Nat :=
  (List.finRange n).map (degree adj)

private def insertDescending (d : Nat) : List Nat → List Nat
  | [] => [d]
  | x :: xs => if x ≤ d then d :: x :: xs else x :: insertDescending d xs

/-- Insertion sort, using structural recursion so the kernel can compute the rows. -/
def sortDescending : List Nat → List Nat
  | [] => []
  | d :: ds => insertDescending d (sortDescending ds)

private theorem insertDescending_perm (d : Nat) (xs : List Nat) :
    (d :: xs).Perm (insertDescending d xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    by_cases h : x ≤ d
    · simp [insertDescending, h]
    · rw [insertDescending, ite_eq_right h]
      exact (List.Perm.swap x d xs).trans (ih.cons x)

private theorem insertDescending_sorted (d : Nat) {xs : List Nat}
    (hs : xs.Pairwise (· ≥ ·)) : (insertDescending d xs).Pairwise (· ≥ ·) := by
  induction hs with
  | nil => simp [insertDescending]
  | @cons x xs hhead htail ih =>
    by_cases h : x ≤ d
    · rw [insertDescending, ite_eq_left h, List.pairwise_cons]
      refine ⟨?_, .cons hhead htail⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact Nat.le_trans (hhead y hy) h
    · rw [insertDescending, ite_eq_right h, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro y hy
      rcases List.mem_cons.mp ((insertDescending_perm d xs).mem_iff.mpr hy) with rfl | hy
      · exact Nat.le_of_lt (Nat.lt_of_not_ge h)
      · exact hhead y hy

theorem sortDescending_perm (ds : List Nat) : ds.Perm (sortDescending ds) := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih => exact (ih.cons d).trans (insertDescending_perm d (sortDescending ds))

theorem sortDescending_sorted (ds : List Nat) : (sortDescending ds).Pairwise (· ≥ ·) := by
  induction ds with
  | nil => exact .nil
  | cons d _ ih => exact insertDescending_sorted d ih

def degreeSequence {n : Nat} (adj : Adjacency n) : List Nat :=
  sortDescending (degreeList adj)

/-- Definition 45 with the ordinary convention that a unique mode counts as one. -/
def degreeModes {n : Nat} (adj : Adjacency n) : List Nat :=
  let ds := degreeList adj
  let distinct := ds.eraseDups
  let maxFrequency := (distinct.map ds.count).max?.getD 0
  distinct.filter (fun d => ds.count d == maxFrequency)

def dd_mode {n : Nat} (adj : Adjacency n) : Nat :=
  (degreeModes adj).length

/-- One Havel–Hakimi reduction on a non-increasing, positive row:
delete the head `d`, decrement the next `d` entries, and sort again. -/
def hhReduce : List Nat → Option (List Nat)
  | [] => none
  | d :: rest =>
      if d ≤ rest.length then
        some (sortDescending ((rest.take d).map (fun x => x - 1) ++ rest.drop d))
      else none

theorem hhReduce_shortens {row next : List Nat} (h : hhReduce row = some next) :
    next.length + 1 = row.length := by
  cases row with
  | nil => simp [hhReduce] at h
  | cons d rest =>
    by_cases hd : d ≤ rest.length
    · simp only [hhReduce, ite_eq_left hd, Option.some.injEq] at h
      rw [← h, ← (sortDescending_perm _).length_eq]
      simp only [List.length_append, List.length_map, List.length_take, List.length_drop,
        List.length_cons, Nat.min_eq_left hd]
      omega
    · simp [hhReduce, hd] at h

private def hhRows : Nat → List Nat → List (List Nat)
  | 0, row => [row]
  | fuel + 1, row => row ::
      (if row.contains 0 then [] else
        match hhReduce row with
        | none => []
        | some next => hhRows fuel next)

/-- Definition 110: keep the initial sorted row and every reduction through
the first row containing a zero. Fuel is sufficient since each reduction
shortens the row by one. -/
def hhTrace (ds : List Nat) : List (List Nat) :=
  hhRows ds.length (sortDescending ds)

def hhFirstZero? (ds : List Nat) : Option Nat :=
  (hhTrace ds).findIdx? (fun row => row.contains 0)

/-- Number of reductions to the first zero. The default 0 when there is no
such row is immaterial here: the witness has first-zero index `some 6`. -/
def hhFirstZero {n : Nat} (adj : Adjacency n) : Nat :=
  (hhFirstZero? (degreeList adj)).getD 0

/-! ## The 29-vertex witness -/

/-- The spine is `0–1–2–3–4–5–6–7–8`. Each positive vertex has an edge
to the listed parent; the entry for root 0 is an unused sentinel. -/
def parent (v : Fin 29) : Fin 29 :=
  #[0, 0, 1, 2, 3, 4, 5, 6, 7,  -- spine 0–8
    0, 0, 0, 0,                 -- leaves 9–12
    1, 1, 1,                    -- leaves 13–15
    3, 3, 3,                    -- leaves 16–18
    4, 4, 4,                    -- leaves 19–21
    7, 7, 7,                    -- leaves 22–24
    8, 8, 8, 8][v.val]'(v.isLt) -- leaves 25–28

private def isParent (u v : Fin 29) : Bool :=
  (v != 0) && (u == parent v)

def counterexampleAdj (u v : Fin 29) : Bool :=
  isParent u v || isParent v u

theorem counterexample_simple : IsSimple counterexampleAdj := by
  constructor
  · decide
  · intro u v
    exact Bool.or_comm (isParent u v) (isParent v u)

theorem parent_lt : ∀ v : Fin 29, v ≠ 0 → (parent v).val < v.val := by decide

private theorem parent_adj (v : Fin 29) (hv : v ≠ 0) :
    counterexampleAdj (parent v) v = true := by
  simp [counterexampleAdj, isParent, hv]

private theorem reachable_from_zero (m : Nat) :
    ∀ v : Fin 29, v.val = m → Reachable counterexampleAdj 0 v := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro v hvm
    by_cases hv : v = 0
    · subst v
      exact .refl
    · have hlt : (parent v).val < m := hvm ▸ parent_lt v hv
      exact .step (ih (parent v).val hlt (parent v) rfl) (parent_adj v hv)

theorem counterexample_connected : Connected counterexampleAdj :=
  ⟨0, rfl, fun v => reachable_from_zero v.val v rfl⟩

theorem counterexample_edgeCount : edgeCount counterexampleAdj = 28 := by decide

theorem counterexample_isTree : IsTree counterexampleAdj :=
  ⟨counterexample_simple, counterexample_connected, counterexample_edgeCount⟩

/-! ## Exact total domination number: six private leaves force six hubs -/

def hubs : VertexSet 29 := fun v => [0, 1, 3, 4, 7, 8].contains v

theorem hubs_card : card hubs = 6 := by decide

theorem hubs_totalDominates : IsTotalDominatingSet counterexampleAdj hubs := by
  unfold IsTotalDominatingSet
  decide

/-- One private leaf of each of the six hubs; the default is unused. -/
def privateLeaf (hub : Fin 29) : Fin 29 :=
  match hub.val with
  | 0 => 9
  | 1 => 13
  | 3 => 16
  | 4 => 19
  | 7 => 22
  | 8 => 25
  | _ => 0

theorem private_leaf_neighbors :
    ∀ hub : Fin 29, hubs hub = true → ∀ u : Fin 29,
      counterexampleAdj u (privateLeaf hub) = true ↔ u = hub := by decide

theorem hubs_forced {D : VertexSet 29} (hD : IsTotalDominatingSet counterexampleAdj D) :
    ∀ hub, hubs hub = true → D hub = true := by
  intro hub hhub
  obtain ⟨u, hu, hedge⟩ := hD (privateLeaf hub)
  have : u = hub := (private_leaf_neighbors hub hhub u).mp hedge
  subst u
  exact hu

theorem totalDomination_lower_bound :
    ∀ D, IsTotalDominatingSet counterexampleAdj D → 6 ≤ card D := by
  intro D hD
  rw [← hubs_card]
  exact card_mono (hubs_forced hD)

theorem counterexample_gamma : TotalDominationNumber counterexampleAdj 6 :=
  ⟨⟨hubs, hubs_totalDominates, hubs_card⟩, totalDomination_lower_bound⟩

/-! ## Degree modes and the Havel–Hakimi prefix -/

theorem counterexample_degreeSequence :
    degreeSequence counterexampleAdj =
      List.replicate 6 5 ++ List.replicate 3 2 ++ List.replicate 20 1 := by decide

theorem counterexample_frequencies :
    let ds := degreeList counterexampleAdj
    ds.count 1 = 20 ∧ ds.count 2 = 3 ∧ ds.count 5 = 6 := by decide

theorem counterexample_modes : degreeModes counterexampleAdj = [1] := by decide

theorem counterexample_dd_mode : dd_mode counterexampleAdj = 1 := by
  simp [dd_mode, counterexample_modes]

theorem counterexample_hhTrace : hhTrace (degreeList counterexampleAdj) =
    [ List.replicate 6 5 ++ List.replicate 3 2 ++ List.replicate 20 1,
      List.replicate 5 4 ++ List.replicate 3 2 ++ List.replicate 20 1,
      List.replicate 4 3 ++ List.replicate 3 2 ++ List.replicate 20 1,
      List.replicate 6 2 ++ List.replicate 20 1,
      List.replicate 3 2 ++ List.replicate 22 1,
      List.replicate 24 1,
      List.replicate 22 1 ++ [0] ] := by
  change hhRows 29 (degreeSequence counterexampleAdj) = _
  rw [counterexample_degreeSequence]
  decide

theorem counterexample_firstZero : hhFirstZero? (degreeList counterexampleAdj) = some 6 := by
  unfold hhFirstZero?
  rw [counterexample_hhTrace]
  decide

theorem counterexample_hhFirstZero : hhFirstZero counterexampleAdj = 6 := by
  simp [hhFirstZero, counterexample_firstZero]

theorem counterexample_rhs :
    dd_mode counterexampleAdj + (29 % 2) * hhFirstZero counterexampleAdj = 7 := by
  rw [counterexample_dd_mode, counterexample_hhFirstZero]

/-- A tree of order greater than two admits a total dominating set strictly
smaller than the purported lower bound, refuting Conjecture #369. -/
theorem graffiti369_refuted :
    ∃ (n : Nat) (adj : Adjacency n), n > 2 ∧ IsTree adj ∧
      ∃ D : VertexSet n, IsTotalDominatingSet adj D ∧
        card D < dd_mode adj + (n % 2) * hhFirstZero adj := by
  refine ⟨29, counterexampleAdj, by decide, counterexample_isTree, hubs,
    hubs_totalDominates, ?_⟩
  rw [hubs_card, counterexample_rhs]
  decide

/-- The exact comparison for the witness: its total domination number is
6 and the proposed lower bound is 7. -/
theorem graffiti369_exact :
    IsTree counterexampleAdj ∧ totalDominationNumber counterexampleAdj = some 6 ∧
      dd_mode counterexampleAdj + (29 % 2) * hhFirstZero counterexampleAdj = 7 ∧ 6 < 7 :=
  ⟨counterexample_isTree, totalDominationNumber_eq_some_iff.mpr counterexample_gamma,
    counterexample_rhs, by decide⟩

#print axioms graffiti369_refuted
#print axioms graffiti369_exact

end Graffiti369
