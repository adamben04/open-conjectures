mod extra;
mod hybrid;
use std::{
    fs,
    io::{BufWriter, Write},
};

const S: i128 = 10_000_000;
const D: i128 = 384 * S * S;
const PERMS: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

fn geo(n: usize) -> (Vec<(usize, usize)>, Vec<Vec<usize>>) {
    let mut es = vec![];
    let mut ix = vec![vec![0; n]; 1 << n];
    for v in 0..(1 << n) {
        for d in 0..n {
            if v & (1 << d) == 0 {
                ix[v][d] = es.len();
                ix[v ^ (1 << d)][d] = es.len();
                es.push((v, d));
            }
        }
    }
    (es, ix)
}

struct Geo {
    reps: Vec<(u16, u16)>,
    pair: Vec<u32>,
    sa: [[u16; 256]; 6],
    aa: [[u16; 4096]; 6],
    ba: [[u16; 4096]; 6],
    forbid: Vec<[bool; 256]>,
    products: Vec<Vec<(usize, usize)>>,
}

impl Geo {
    fn new() -> Self {
        let (es, ix) = geo(3);
        let mut sq = vec![];
        for i in 0..3 {
            for j in i + 1..3 {
                for v in 0..8 {
                    if v & ((1 << i) | (1 << j)) == 0 {
                        sq.push(
                            (1u16 << ix[v][i])
                                | (1u16 << ix[v][j])
                                | (1u16 << ix[v ^ (1 << j)][i])
                                | (1u16 << ix[v ^ (1 << i)][j]),
                        );
                    }
                }
            }
        }
        let valid: Vec<u16> = (0..4096)
            .filter(|m| sq.iter().all(|&q| m & q != q))
            .collect();
        assert_eq!(valid.len(), 2902);
        let mut image = vec![[0u16; 48]; 4096];
        for (pi, p) in PERMS.iter().enumerate() {
            for t in 0..8 {
                let mv = |v: usize| {
                    p.iter()
                        .enumerate()
                        .fold(t, |r, (i, &q)| r ^ (((v >> i) & 1) << q))
                };
                let map: Vec<_> = es.iter().map(|&(v, d)| ix[mv(v)][p[d]]).collect();
                for m in 1usize..4096 {
                    image[m][8 * pi + t] =
                        image[m & (m - 1)][8 * pi + t] | (1 << map[m.trailing_zeros() as usize]);
                }
            }
        }
        let mut reps = vec![];
        let mut pair = vec![u32::MAX; 1 << 24];
        for (ai, &a) in valid.iter().enumerate() {
            for &b in &valid[ai..] {
                if pair[((a as usize) << 12) | b as usize] != u32::MAX {
                    continue;
                }
                let id = reps.len() as u32;
                reps.push((a, b));
                for k in 0..48 {
                    let i = image[a as usize][k] as usize;
                    let j = image[b as usize][k] as usize;
                    pair[(i << 12) | j] = id;
                    pair[(j << 12) | i] = id;
                }
            }
        }
        assert_eq!(reps.len(), 90179);
        let mut sa = [[0; 256]; 6];
        let mut aa = [[0; 4096]; 6];
        let mut ba = [[0; 4096]; 6];
        for k in 0..3 {
            for bit in 0..2 {
                let ds: Vec<_> = (0..3).filter(|&j| j != k).collect();
                let mut s = [0; 8];
                let mut a = [0; 12];
                let mut b = [0; 12];
                for (l, &(u, d)) in es.iter().enumerate() {
                    let v = (bit << k) | (((u >> 1) & 1) << ds[0]) | (((u >> 2) & 1) << ds[1]);
                    match d {
                        0 => s[v] = 1u16 << l,
                        _ if u & 1 == 0 => a[ix[v][ds[d - 1]]] = 1u16 << l,
                        _ => b[ix[v][ds[d - 1]]] = 1u16 << l,
                    }
                }
                fn table(dst: &mut [u16], map: &[u16]) {
                    for j in 1..dst.len() {
                        dst[j] = dst[j & (j - 1)] | map[j.trailing_zeros() as usize];
                    }
                }
                table(&mut sa[2 * k + bit], &s);
                table(&mut aa[2 * k + bit], &a);
                table(&mut ba[2 * k + bit], &b);
            }
        }
        let mut forbid = vec![[false; 256]; 4096];
        for (r, ff) in forbid.iter_mut().enumerate() {
            for (e, &(v, d)) in es.iter().enumerate() {
                if r & (1 << e) != 0 {
                    let q = (1 << v) | (1 << (v ^ (1 << d)));
                    for (s, f) in ff.iter_mut().enumerate() {
                        *f |= s & q == q;
                    }
                }
            }
        }
        // A reusable table of indices for the three historical Gram blocks.
        let f = |m: u16, u: usize, r: usize, i: usize| -> usize {
            let v = u ^ (1 << r);
            let e = [ix[u][i], ix[v][i], ix[u ^ (1 << i)][r]];
            e.iter()
                .enumerate()
                .map(|(k, &q)| ((m as usize >> q) & 1) << k)
                .sum()
        };
        let products = reps
            .iter()
            .map(|&(a, b)| {
                let mut result = vec![];
                for (a, b) in [(a, b), (b, a)] {
                    for u in 0..8 {
                        for [r, i, j] in PERMS {
                            let x = (a >> ix[u][r]) & 1;
                            let y = (b >> ix[u][r]) & 1;
                            if x > y {
                                continue;
                            }
                            let w = 8 - y as usize;
                            result.push((
                                (x + y) as usize,
                                (f(a, u, r, i) * w + f(b, u, r, i)) * (w * (8 - x as usize))
                                    + f(a, u, r, j) * w
                                    + f(b, u, r, j),
                            ));
                        }
                    }
                }
                result
            })
            .collect();
        Self {
            reps,
            pair,
            sa,
            aa,
            ba,
            forbid,
            products,
        }
    }
    #[inline(always)]
    fn crossing(&self, a: usize, b: usize, s: usize) -> [usize; 3] {
        let layer = |i: usize| (self.aa[i][a] | self.ba[i][b] | self.sa[i][s]) as usize;
        std::array::from_fn(|j| self.pair[(layer(2 * j) << 12) | layer(2 * j + 1)] as usize)
    }
}

fn gram(path: &str, dims: &[usize]) -> Vec<Vec<i128>> {
    let text = fs::read_to_string(path).unwrap();
    let mut t = text.split_whitespace().map(|x| x.parse::<i128>().unwrap());
    let out = dims
        .iter()
        .map(|&dim| {
            let r = usize::try_from(t.next().unwrap()).unwrap();
            assert!(r <= 256);
            let l: Vec<_> = (0..dim * r)
                .map(|_| {
                    let v = t.next().unwrap();
                    assert!((-1_000_000_000..=1_000_000_000).contains(&v));
                    v
                })
                .collect();
            (0..dim * dim)
                .map(|k| {
                    (0..r)
                        .map(|j| l[k / dim * r + j] * l[k % dim * r + j])
                        .sum()
                })
                .collect()
        })
        .collect();
    assert!(t.next().is_none());
    out
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args.get(1).is_some_and(|s| s == "hybrid-dump") {
        hybrid::Hybrid::new().dump();
        return;
    }
    let g = Geo::new();
    let x = extra::Extra::new();
    let mut dims = vec![64, 56, 49];
    let more = args.get(4).is_some_and(|s| s == "extra" || s == "hybrid");
    if more {
        dims.extend(&x.dims);
    }
    let y = if args.get(4).is_some_and(|s| s == "hybrid") {
        Some(hybrid::Hybrid::new())
    } else {
        None
    };
    if let Some(y) = &y {
        dims.extend(&y.dims);
    }
    let q = gram(args.get(1).map_or("baseline.txt", String::as_str), &dims);
    let partial: Vec<i128> = g
        .reps
        .iter()
        .enumerate()
        .map(|(h, &(a, b))| {
            4 * S * S * (a.count_ones() + b.count_ones()) as i128
                + g.products[h].iter().map(|&(j, k)| q[j][k]).sum::<i128>()
        })
        .collect();
    let mut all = None;
    if let Some(path) = args.get(2).filter(|p| *p != "-") {
        all = Some(BufWriter::new(fs::File::create(path).unwrap()));
    }
    let mut best = i128::MIN;
    let mut winner = (0, 0, 0);
    let mut checked: u64 = 0;
    let mut scored: u64 = 0;
    for (h, &(a, b)) in g.reps.iter().enumerate() {
        for s in 0..256 {
            if g.forbid[(a & b) as usize][s] {
                continue;
            }
            checked += 1;
            let c = g.crossing(a as usize, b as usize, s);
            let mask = s | ((a as usize) << 8) | ((b as usize) << 20);
            let mut v = partial[h] + partial[c[0]] + partial[c[1]] + partial[c[2]];
            if more && c.iter().all(|&i| i >= h) {
                for j in x.indices(mask as u32) {
                    let (t, k) = x.decode[j as usize];
                    v += q[t + 3][k] * x.mult[j as usize];
                }
                if let Some(y) = &y {
                    for j in y.indices(mask as u32) {
                        let (t, k) = y.decode[j as usize];
                        v += q[t + 10][k] * y.mult[j as usize];
                    }
                }
            } else if more {
                continue;
            }
            scored += 1;
            if v > best {
                best = v;
                winner = (a, b, s);
            }
            if let Some(f) = all.as_mut() {
                if c.iter().all(|&i| i >= h) {
                    for i in [
                        h,
                        c[0],
                        c[1],
                        c[2],
                        (s | ((a as usize) << 8) | ((b as usize) << 20)),
                    ] {
                        f.write_all(&(i as u32).to_le_bytes()).unwrap();
                    }
                }
            }
        }
    }
    assert_eq!(checked, 13_150_453);
    assert_eq!(scored, if more { 3_312_331 } else { checked });
    assert!(best > 0);
    println!("Checked {checked} completions ({scored} scores); max {best}/{D} = {}.{:012}...; winner {winner:x?}",best/D,(best%D)*1_000_000_000_000/D);
    if let Some(f) = all.as_mut() {
        f.flush().unwrap();
    }
    if let Some(path) = args.get(3).filter(|p| *p != "-") {
        let mut f = BufWriter::new(fs::File::create(path).unwrap());
        for (h, &(a, b)) in g.reps.iter().enumerate() {
            f.write_all(&(a.count_ones() + b.count_ones()).to_le_bytes())
                .unwrap();
            f.write_all(&(g.products[h].len() as u32).to_le_bytes())
                .unwrap();
            for &(t, k) in &g.products[h] {
                f.write_all(&((t * 4096 + k) as u16).to_le_bytes()).unwrap();
            }
        }
        f.flush().unwrap();
    }
}
