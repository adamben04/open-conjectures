import Std

namespace Graffiti2Dom

open scoped List

/-- A finite graph on `0,...,n-1`; only adjacency on this vertex set matters. -/
structure Graph where
  n : Nat
  adj : Nat → Nat → Bool

def Graph.vertices (g : Graph) := List.range g.n

def Graph.Simple (g : Graph) : Prop :=
  (∀ u ∈ g.vertices, g.adj u u = false) ∧
  (∀ u ∈ g.vertices, ∀ v ∈ g.vertices, g.adj u v = g.adj v u)

def Graph.neighbors (g : Graph) (v : Nat) := g.vertices.filter (g.adj v)

/-- An exact-length walk. For vertices in the domain, the least walk length is
the usual (shortest-path) distance. -/
inductive Walk (g : Graph) : Nat → Nat → Nat → Prop where
  | nil (u) : Walk g 0 u u
  | cons {k u v w} (hv : v ∈ g.vertices) (h : g.adj u v = true) (t : Walk g k v w) :
      Walk g (k + 1) u w

def Graph.Connected (g : Graph) : Prop :=
  ∀ u ∈ g.vertices, ∀ v ∈ g.vertices, ∃ k, Walk g k u v

/-- A diameter of `d` is an all-pairs upper bound with a pair attaining it. -/
def IsDiameter (g : Graph) (d : Nat) : Prop :=
  (∀ u ∈ g.vertices, ∀ v ∈ g.vertices, ∃ k ≤ d, Walk g k u v) ∧
  (∃ u ∈ g.vertices, ∃ v ∈ g.vertices, ∀ k < d, ¬ Walk g k u v)

/-- All subsets have a canonical representation: a sublist of the ordered,
duplicate-free vertex list (or of an open neighborhood for local independence). -/
def independent (g : Graph) (s : List Nat) : Bool :=
  s.all fun u => s.all fun v => !g.adj u v

def IsIndependenceNumber (g : Graph) (k : Nat) : Prop :=
  (∃ s, s <+ g.vertices ∧ independent g s = true ∧ s.length = k) ∧
  (∀ s, s <+ g.vertices → independent g s = true → s.length ≤ k)

/-- `k` is the maximum local independence; `x` lists all vertices attaining it.
The fourth clause is exactly attainment by an independent subset of the open
neighborhood, where it inherits the original graph adjacency. -/
def IsLocalMaximum (g : Graph) (k : Nat) (x : List Nat) : Prop :=
  x <+ g.vertices ∧ x ≠ [] ∧
  (∀ v ∈ g.vertices, ∀ s, s <+ g.neighbors v → independent g s = true → s.length ≤ k) ∧
  (∀ v ∈ g.vertices, v ∈ x ↔
    ∃ s, s <+ g.neighbors v ∧ independent g s = true ∧ s.length = k)

/-- UHD def. 90. Counting neighbors in a subset counts distinct vertices. -/
def twoDominating (g : Graph) (s : List Nat) : Bool :=
  g.vertices.all fun v => s.contains v || decide (2 ≤ (s.filter (g.adj v)).length)

def IsTwoDominationNumber (g : Graph) (k : Nat) : Prop :=
  (∃ s, s <+ g.vertices ∧ twoDominating g s = true ∧ s.length = k) ∧
  (∀ s, s <+ g.vertices → twoDominating g s = true → k ≤ s.length)

/-- UHD def. 114: count distinct *graph* degrees among the open neighbors. -/
def disparity (g : Graph) (v : Nat) : Nat :=
  ((g.neighbors v).map fun u => (g.neighbors u).length).eraseDups.length

def minDisparity (g : Graph) : Nat := ((g.vertices.map (disparity g)).min?).getD 0

private def insDegree (d : Nat) : List Nat → List Nat
  | [] => [d]
  | e :: es => if d ≤ e then d :: e :: es else e :: insDegree d es

private theorem insDegree_perm (d : Nat) (ds : List Nat) : (insDegree d ds).Perm (d :: ds) := by
  induction ds with
  | nil => exact .refl _
  | cons e es ih =>
    by_cases h : d ≤ e
    · simp [insDegree, h]
    · rw [insDegree, ite_eq_right h]
      exact (ih.cons e).trans (.swap _ _ _)

private theorem insDegree_sorted (d : Nat) {ds : List Nat} (hs : ds.Pairwise (· ≤ ·)) :
    (insDegree d ds).Pairwise (· ≤ ·) := by
  induction ds with
  | nil => simp [insDegree]
  | cons e es ih =>
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp hs
    by_cases h : d ≤ e
    · rw [insDegree, ite_eq_left h, List.pairwise_cons]
      refine ⟨?_, hs⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | hm
      · exact he ▸ h
      · exact Nat.le_trans h (hl x hm)
    · rw [insDegree, ite_eq_right h, List.pairwise_cons]
      refine ⟨?_, ih ht⟩
      intro x hx
      rcases List.mem_cons.mp ((insDegree_perm d es).mem_iff.mp hx) with he | hm
      · exact he ▸ (Nat.le_of_lt (Nat.lt_of_not_ge h))
      · exact hl x hm

def degreeSequence (g : Graph) : List Nat :=
  (g.vertices.map fun v => (g.neighbors v).length).foldr insDegree []

theorem degreeSequence_spec (g : Graph) :
    (degreeSequence g).Pairwise (· ≤ ·) ∧
      (degreeSequence g).Perm (g.vertices.map fun v => (g.neighbors v).length) := by
  unfold degreeSequence
  induction (g.vertices.map fun v => (g.neighbors v).length) with
  | nil => exact ⟨.nil, .nil⟩
  | cons d ds ih =>
    exact ⟨insDegree_sorted d ih.1, (insDegree_perm d _).trans (ih.2.cons d)⟩

/-- UHD def. 89: largest admissible prefix length of sorted degrees.
`sum / 2` is the edge count by the handshake lemma; for integer prefix sums,
rounding the threshold down does not change admissibility. -/
def annihilation (g : Graph) : Nat :=
  let ds := degreeSequence g
  (((List.range (g.n + 1)).filter fun k => (ds.take k).sum ≤ ds.sum / 2).max?).getD 0

/-- The #382d inequality with the positive factor 2 cleared. -/
def Conjecture382d : Prop :=
  ∀ (g : Graph), g.Simple → g.Connected → 2 < g.n →
    ∀ d a t x k, IsDiameter g d → IsIndependenceNumber g a →
      IsLocalMaximum g t x → IsTwoDominationNumber g k →
      2 * k ≤ d * (a + x.length)

/-- Natural division is the specified floor (denominator positive). -/
def Conjecture400c : Prop :=
  ∀ (g : Graph), g.Simple → g.Connected → 2 < g.n →
    ∀ k, IsTwoDominationNumber g k → k ≤ 3 * annihilation g / minDisparity g

/-! ### Reusable finite checks and their soundness -/

private def simpleOK (g : Graph) : Bool :=
  g.vertices.all fun u => !g.adj u u && g.vertices.all fun v => g.adj u v == g.adj v u

private theorem simple_of_ok (g : Graph) (h : simpleOK g = true) : g.Simple := by
  have h' := List.all_eq_true.mp h
  constructor
  · intro u hu
    have h₁ := ((Bool.and_eq_true _ _).mp (h' u hu)).1
    simpa using h₁
  · intro u hu v hv
    have h₂ := ((Bool.and_eq_true _ _).mp (h' u hu)).2
    simpa using List.all_eq_true.mp h₂ v hv

/-- Searches all walks of length at most `k`. -/
private def walkOK (g : Graph) : Nat → Nat → Nat → Bool
  | 0, u, v => u == v
  | k + 1, u, v => (u == v) || (g.neighbors u).any (fun w => walkOK g k w v)

private theorem walk_of_ok (g : Graph) (k u v : Nat) (h : walkOK g k u v = true) :
    ∃ i ≤ k, Walk g i u v := by
  induction k generalizing u with
  | zero =>
    have e : u = v := by simpa [walkOK] using h
    exact ⟨0, Nat.le_refl _, e ▸ Walk.nil u⟩
  | succ k ih =>
    rcases (Bool.or_eq_true _ _).mp h with e | e
    · have eq : u = v := by simpa using e
      exact ⟨0, Nat.zero_le _, eq ▸ Walk.nil u⟩
    · obtain ⟨w, hw, hwv⟩ := List.any_eq_true.mp e
      obtain ⟨i, hi, hwalk⟩ := ih w hwv
      exact ⟨i + 1, Nat.succ_le_succ hi, Walk.cons (List.mem_filter.mp hw).1
        (List.mem_filter.mp hw).2 hwalk⟩

private theorem Walk.append {g : Graph} {i j u v w : Nat}
    (h : Walk g i u v) (t : Walk g j v w) : Walk g (j + i) u w := by
  induction h with
  | nil => exact t
  | cons hv h _ ih => exact Walk.cons hv h (ih t)

/-- Check every sublist of the requested size, with a chosen prefix. -/
private def checkSized (test : List Nat → Bool) : List Nat → Nat → List Nat → Bool
  | _, 0, pre => test pre
  | [], _ + 1, _ => true
  | v :: vs, k + 1, pre =>
    checkSized test vs (k + 1) pre && checkSized test vs k (pre ++ [v])

private theorem checkSized_sound {test : List Nat → Bool} {s pool : List Nat}
    (hs : s <+ pool) (k : Nat) (pre : List Nat) (hk : s.length = k)
    (h : checkSized test pool k pre = true) : test (pre ++ s) = true := by
  induction hs generalizing k pre with
  | slnil =>
    subst k
    simpa [checkSized] using h
  | cons v _ ih =>
    cases k with
    | zero =>
      have he := List.eq_nil_of_length_eq_zero hk
      simpa [checkSized, he] using h
    | succ k => exact ih _ _ hk ((Bool.and_eq_true _ _).mp h).1
  | cons_cons v _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have h' := ih k (pre ++ [v]) (Nat.succ.inj hk) ((Bool.and_eq_true _ _).mp h).2
      simpa [List.append_assoc] using h'

private theorem independent_sublist {g : Graph} {s t : List Nat}
    (h : s <+ t) (ht : independent g t = true) : independent g s = true := by
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  exact List.all_eq_true.mp (List.all_eq_true.mp ht u (h.subset hu)) v (h.subset hv)

private theorem independent_lt_of_check {g : Graph} {pool s : List Nat} {k : Nat}
    (h : checkSized (fun t => !independent g t) pool k [] = true)
    (hs : s <+ pool) (hi : independent g s = true) : s.length < k := by
  apply Nat.lt_of_not_ge
  intro hle
  have htake := List.take_sublist k s
  have hc := checkSized_sound (htake.trans hs) k []
    (by simp [List.length_take, Nat.min_eq_left hle]) h
  simp [independent_sublist htake hi] at hc

/-! ### WOWII #382d: the 19-vertex rook-board witness -/

private def rookSquares : Array (Nat × Nat) :=
  #[(0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5),
    (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5)]

private def hubNeighbors : List Nat := [0, 1, 8, 15]

private def rookAdj (u v : Nat) : Bool :=
  if u == 18 then hubNeighbors.contains v
  else if v == 18 then hubNeighbors.contains u
  else
    let a := rookSquares[u]!
    let b := rookSquares[v]!
    u != v && (a.1 == b.1 || a.2 == b.2)

def rookGraph : Graph := ⟨19, rookAdj⟩

private theorem rook_simple : rookGraph.Simple := simple_of_ok _ (by decide)

private theorem rook_diameter : IsDiameter rookGraph 2 := by
  constructor
  · have h : (rookGraph.vertices.all fun u =>
        rookGraph.vertices.all fun v => walkOK rookGraph 2 u v) = true := by decide
    intro u hu v hv
    exact walk_of_ok _ _ _ _ (List.all_eq_true.mp (List.all_eq_true.mp h u hu) v hv)
  · refine ⟨0, by decide, 1, by decide, ?_⟩
    intro k hk h
    cases k with
    | zero => cases h
    | succ k =>
      have he : k = 0 := by omega
      subst k
      cases h with
      | cons _ e t =>
        cases t
        exact Bool.noConfusion (show false = true from e)

private theorem rook_connected : rookGraph.Connected := by
  intro u hu v hv
  obtain ⟨k, _, h⟩ := rook_diameter.1 u hu v hv
  exact ⟨k, h⟩

private theorem rook_alpha : IsIndependenceNumber rookGraph 4 := by
  refine ⟨⟨[4, 7, 17, 18], by decide, by decide, rfl⟩, ?_⟩
  intro s hs hi
  have h : checkSized (fun t => !independent rookGraph t) rookGraph.vertices 5 [] = true :=
    by decide +kernel
  exact Nat.le_of_lt_succ (independent_lt_of_check h hs hi)

private theorem rook_local : IsLocalMaximum rookGraph 4 [18] := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro v _ s hs hi
    exact rook_alpha.2 s (hs.trans List.filter_sublist) hi
  · have h : (rookGraph.vertices.all fun v => v == 18 ||
        checkSized (fun t => !independent rookGraph t) (rookGraph.neighbors v) 4 []) = true :=
        by decide +kernel
    intro v hv
    constructor
    · intro hm
      have he : v = 18 := by simpa using hm
      subst v
      exact ⟨hubNeighbors, by decide, by decide, rfl⟩
    · rintro ⟨s, hs, hi, hlen⟩
      rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp h v hv) with he | hc
      · simpa using he
      · exact False.elim (Nat.ne_of_lt (independent_lt_of_check hc hs hi) hlen)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rook_no_small_dom : ((List.range 6).all fun k =>
    checkSized (fun t => !twoDominating rookGraph t) rookGraph.vertices k []) = true := by
  decide +kernel

private theorem rook_domination : IsTwoDominationNumber rookGraph 6 := by
  refine ⟨⟨[1, 3, 6, 16, 17, 18], by decide, by decide, rfl⟩, ?_⟩
  intro s hs hd
  apply Nat.le_of_not_gt
  intro hm
  have hr : s.length ∈ List.range 6 := List.mem_range.mpr hm
  have h := checkSized_sound hs s.length [] rfl (List.all_eq_true.mp rook_no_small_dom _ hr)
  simp [hd] at h

theorem refute382d : ¬ Conjecture382d := by
  intro h
  have bad := h rookGraph rook_simple rook_connected (by decide) 2 4 4 [18] 6
    rook_diameter rook_alpha rook_local rook_domination
  exact (by decide : ¬ 2 * 6 ≤ 2 * (4 + ([18] : List Nat).length)) bad

/-! ### WOWII #400c: four cliques with distinct degree levels -/

private def crossEdges : List (Nat × Nat) := [
  (2, 12), (3, 13), (3, 33), (4, 14), (4, 19), (4, 38), (5, 15), (5, 16),
  (5, 28), (5, 29), (6, 16), (6, 18), (6, 19), (6, 27), (6, 36), (7, 17),
  (7, 18), (7, 27), (7, 37), (7, 38), (7, 39), (8, 15), (8, 18), (8, 26),
  (8, 29), (8, 37), (8, 38), (8, 39), (9, 15), (9, 17), (9, 18), (9, 19),
  (9, 26), (9, 29), (9, 36), (9, 39), (13, 23), (14, 25), (14, 27), (15, 34),
  (16, 27), (16, 28), (16, 35), (17, 26), (17, 28), (17, 38), (17, 39), (18, 35),
  (18, 36), (18, 39), (19, 26), (19, 27), (19, 28), (19, 29), (19, 38), (22, 32),
  (23, 33), (24, 34), (24, 36), (24, 39), (25, 35), (25, 37), (25, 39), (26, 36),
  (27, 37), (28, 34), (28, 37), (28, 38), (29, 35), (29, 37), (29, 38), (29, 39)]

private def cliqueAdj (u v : Nat) : Bool :=
  u != v && (u / 10 == v / 10 || crossEdges.contains (min u v, max u v))

def cliqueGraph : Graph := ⟨40, cliqueAdj⟩

private theorem clique_simple : cliqueGraph.Simple := simple_of_ok _ (by decide)

set_option maxHeartbeats 0 in
private theorem clique_connected : cliqueGraph.Connected := by
  have h : (cliqueGraph.vertices.all fun v =>
    walkOK cliqueGraph 2 v 6 && walkOK cliqueGraph 2 6 v) = true := by decide +kernel
  intro u hu v hv
  obtain ⟨i, _, hi⟩ := walk_of_ok _ 2 u 6 ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h u hu)).1
  obtain ⟨j, _, hj⟩ := walk_of_ok _ 2 6 v ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h v hv)).2
  exact ⟨j + i, hi.append hj⟩

private def inBlock (b v : Nat) : Bool := v / 10 == b

private def supportsOK : Bool := (List.range 4).all fun b =>
  [10 * b, 10 * b + 1].all fun u =>
    cliqueGraph.vertices.all fun v => !cliqueGraph.adj u v || inBlock b v

private theorem supports_internal : supportsOK = true := by decide

private theorem two_members {a b : Nat} {s : List Nat}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : 2 ≤ s.length := by
  cases s with
  | nil => simp at ha
  | cons v t =>
    cases t with
    | nil =>
      simp at ha hb
      exact False.elim (hne (ha.trans hb.symm))
    | cons => simp

private theorem enough_in_block {s : List Nat} (hs : s <+ cliqueGraph.vertices)
    (hd : twoDominating cliqueGraph s = true) {b : Nat} (hb : b < 4) :
    2 ≤ (s.filter (inBlock b)).length := by
  have enough (u : Nat) (hu' : u = 10 * b ∨ u = 10 * b + 1) (hout : u ∉ s) :
      2 ≤ (s.filter (inBlock b)).length := by
    have hum : u ∈ [10 * b, 10 * b + 1] := by simpa using hu'
    have huv : u ∈ cliqueGraph.vertices := by
      change u ∈ List.range 40
      rw [List.mem_range]
      omega
    have hdom := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hd u huv)
    have hcount : 2 ≤ (s.filter (cliqueGraph.adj u)).length := by
      rcases hdom with hin | hcount
      · exact False.elim (hout (List.contains_iff_mem.mp hin))
      · simpa using hcount
    have he : (s.filter (inBlock b)).filter (cliqueGraph.adj u) = s.filter (cliqueGraph.adj u) := by
      simp only [List.filter_filter]
      apply List.filter_congr
      intro v hv
      have h := List.all_eq_true.mp
        (List.all_eq_true.mp (List.all_eq_true.mp supports_internal b (List.mem_range.mpr hb)) u hum)
        v (hs.subset hv)
      cases ea : cliqueGraph.adj u v with
      | false => simp
      | true => simpa [ea] using h
    rw [← he] at hcount
    exact Nat.le_trans hcount (List.length_filter_le _ _)
  by_cases h0 : 10 * b ∈ s
  · by_cases h1 : 10 * b + 1 ∈ s
    · have h0b : inBlock b (10 * b) = true := by
        simp only [inBlock, beq_iff_eq]; omega
      have h1b : inBlock b (10 * b + 1) = true := by
        simp only [inBlock, beq_iff_eq]; omega
      exact two_members (List.mem_filter.mpr ⟨h0, h0b⟩) (List.mem_filter.mpr ⟨h1, h1b⟩) (by omega)
    · exact enough _ (.inr rfl) h1
  · exact enough _ (.inl rfl) h0

/-- The four filters partition the valid vertices; even on an arbitrary list
their lengths sum to at most the length of the list. -/
private theorem four_counts (s : List Nat) :
    (s.filter (inBlock 0)).length + (s.filter (inBlock 1)).length +
      (s.filter (inBlock 2)).length + (s.filter (inBlock 3)).length ≤ s.length := by
  induction s with
  | nil => decide
  | cons v s ih =>
    simp only [List.filter_cons, List.length_cons]
    simp only [inBlock, beq_iff_eq]
    split <;> split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem clique_domination : IsTwoDominationNumber cliqueGraph 8 := by
  refine ⟨⟨[0, 1, 10, 11, 20, 21, 30, 31], by decide, by decide, rfl⟩, ?_⟩
  intro s hs hd
  have h0 := enough_in_block hs hd (b := 0) (by decide)
  have h1 := enough_in_block hs hd (b := 1) (by decide)
  have h2 := enough_in_block hs hd (b := 2) (by decide)
  have h3 := enough_in_block hs hd (b := 3) (by decide)
  have := four_counts s
  omega

set_option maxHeartbeats 0 in
private theorem clique_disp : minDisparity cliqueGraph = 9 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem clique_annihilation : annihilation cliqueGraph = 23 := by decide +kernel

theorem refute400c : ¬ Conjecture400c := by
  intro h
  have bad := h cliqueGraph clique_simple clique_connected (by decide) 8 clique_domination
  rw [clique_annihilation, clique_disp] at bad
  exact (by decide : ¬ 8 ≤ 3 * 23 / 9) bad

end Graffiti2Dom

#print axioms Graffiti2Dom.refute382d
#print axioms Graffiti2Dom.refute400c
