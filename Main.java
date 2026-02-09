import java.io.*;
import java.util.*;

public class Main {
    static final class FastScanner {
        private final InputStream in;
        private final byte[] buffer = new byte[1 << 16];
        private int ptr = 0, len = 0;

        FastScanner(InputStream in) {
            this.in = in;
        }

        private int read() throws IOException {
            if (ptr >= len) {
                len = in.read(buffer);
                ptr = 0;
                if (len <= 0) return -1;
            }
            return buffer[ptr++];
        }

        int nextInt() throws IOException {
            int c;
            do {
                c = read();
                if (c == -1) return Integer.MIN_VALUE;
            } while (c <= ' ');
            int sgn = 1;
            if (c == '-') {
                sgn = -1;
                c = read();
            }
            int x = 0;
            while (c > ' ') {
                x = x * 10 + (c - '0');
                c = read();
            }
            return x * sgn;
        }
    }

    static final class IntList {
        int[] a;
        int sz;

        IntList(int cap) {
            a = new int[Math.max(1, cap)];
        }

        void add(int v) {
            if (sz == a.length) a = Arrays.copyOf(a, sz << 1);
            a[sz++] = v;
        }

        int size() {
            return sz;
        }

        int get(int i) {
            return a[i];
        }

        int[] toArray() {
            return Arrays.copyOf(a, sz);
        }
    }

    static final class LongList {
        long[] a;
        int sz;

        LongList(int cap) {
            a = new long[Math.max(1, cap)];
        }

        void add(long v) {
            if (sz == a.length) a = Arrays.copyOf(a, sz << 1);
            a[sz++] = v;
        }

        long[] toArray() {
            return Arrays.copyOf(a, sz);
        }
    }

    static final class ChildData {
        final int[] packed;   // (dist<<1) | weightBit
        final int[] prefix;   // prefix sums of weightBit, length packed.length+1

        ChildData(int[] packed, int[] prefix) {
            this.packed = packed;
            this.prefix = prefix;
        }
    }

    static final class CentroidData {
        final long[] allPacked;   // (dist<<(2*B)) | (childId<<B) | nodeId
        final int[] allPrefix;    // prefix sums of weights, length allPacked.length+1
        final ChildData[] children;
        final int[] workPtr;

        CentroidData(long[] allPacked, int[] allPrefix, ChildData[] children) {
            this.allPacked = allPacked;
            this.allPrefix = allPrefix;
            this.children = children;
            this.workPtr = new int[children.length];
        }
    }

    static final class Graph {
        final int n;
        final int[] head;
        final int[] to;
        final int[] next;
        int ei = 0;

        Graph(int n, int mUndirectedEdges) {
            this.n = n;
            head = new int[n + 1];
            Arrays.fill(head, -1);
            to = new int[mUndirectedEdges * 2];
            next = new int[mUndirectedEdges * 2];
        }

        void addEdge(int u, int v) {
            to[ei] = v;
            next[ei] = head[u];
            head[u] = ei++;
            to[ei] = u;
            next[ei] = head[v];
            head[v] = ei++;
        }
    }

    static final int B = 20;
    static final long MASK = (1L << B) - 1L;
    static final int DIST_SHIFT = 2 * B;
    static final int CHILD_SHIFT = B;

    static long packAll(int dist, int childId, int nodeId) {
        return (((long) dist) << DIST_SHIFT) | (((long) childId) << CHILD_SHIFT) | (nodeId & MASK);
    }

    static int unpackNode(long packed) {
        return (int) (packed & MASK);
    }

    static int unpackChild(long packed) {
        return (int) ((packed >>> CHILD_SHIFT) & MASK);
    }

    static int unpackDist(long packed) {
        return (int) (packed >>> DIST_SHIFT);
    }

    static int treeCut(int n, int k, int[][] edges) {
        if (n <= 1) return 0;
        int required = n - k;
        if (required <= 1) return 0;

        int expandedN = 2 * n - 1;
        int midBase = n;
        Graph g = new Graph(expandedN, 2 * (n - 1));
        for (int i = 0; i < n - 1; i++) {
            int u = edges[i][0];
            int v = edges[i][1];
            int mid = midBase + 1 + i;
            g.addEdge(u, mid);
            g.addEdge(mid, v);
        }

        boolean[] blocked = new boolean[expandedN + 1];
        int[] seen = new int[expandedN + 1];
        int[] parent = new int[expandedN + 1];
        int[] size = new int[expandedN + 1];
        int stamp = 1;

        ArrayList<CentroidData> centroidData = new ArrayList<>();
        IntList compStack = new IntList(expandedN);
        compStack.add(1);

        int[] stackNode = new int[expandedN];
        int[] stackPar = new int[expandedN];
        int sp;

        while (compStack.sz > 0) {
            int root = compStack.a[--compStack.sz];
            if (root <= 0 || root > expandedN || blocked[root]) continue;

            stamp++;
            IntList order = new IntList(64);
            sp = 0;
            stackNode[sp] = root;
            stackPar[sp] = 0;
            sp++;
            seen[root] = stamp;
            parent[root] = 0;

            while (sp > 0) {
                int u = stackNode[--sp];
                int p = stackPar[sp];
                parent[u] = p;
                order.add(u);
                for (int e = g.head[u]; e != -1; e = g.next[e]) {
                    int v = g.to[e];
                    if (blocked[v] || v == p) continue;
                    if (seen[v] == stamp) continue;
                    seen[v] = stamp;
                    stackNode[sp] = v;
                    stackPar[sp] = u;
                    sp++;
                }
            }

            int total = order.size();
            for (int i = total - 1; i >= 0; i--) {
                int u = order.get(i);
                int s = 1;
                for (int e = g.head[u]; e != -1; e = g.next[e]) {
                    int v = g.to[e];
                    if (blocked[v] || seen[v] != stamp) continue;
                    if (parent[v] == u) s += size[v];
                }
                size[u] = s;
            }

            int centroid = -1;
            int best = Integer.MAX_VALUE;
            for (int i = 0; i < total; i++) {
                int u = order.get(i);
                int maxPart = total - size[u];
                for (int e = g.head[u]; e != -1; e = g.next[e]) {
                    int v = g.to[e];
                    if (blocked[v] || seen[v] != stamp) continue;
                    if (parent[v] == u) maxPart = Math.max(maxPart, size[v]);
                }
                if (maxPart < best) {
                    best = maxPart;
                    centroid = u;
                }
            }
            if (centroid == -1) continue;

            int deg = 0;
            for (int e = g.head[centroid]; e != -1; e = g.next[e]) {
                int v = g.to[e];
                if (!blocked[v] && seen[v] == stamp) deg++;
            }

            int[] neigh = new int[deg];
            deg = 0;
            for (int e = g.head[centroid]; e != -1; e = g.next[e]) {
                int v = g.to[e];
                if (!blocked[v] && seen[v] == stamp) neigh[deg++] = v;
            }

            LongList all = new LongList(total);
            all.add(packAll(0, 0, centroid));
            IntList[] childLists = new IntList[deg];
            for (int i = 0; i < deg; i++) childLists[i] = new IntList(16);

            int[] stN = stackNode;
            int[] stP = stackPar;
            int[] stD = new int[expandedN];

            for (int i = 0; i < deg; i++) {
                int start = neigh[i];
                int childId = i + 1;
                sp = 0;
                stN[sp] = start;
                stP[sp] = centroid;
                stD[sp] = 1;
                sp++;
                while (sp > 0) {
                    int u = stN[--sp];
                    int p = stP[sp];
                    int d = stD[sp];
                    all.add(packAll(d, childId, u));
                    int w = (u <= n) ? 1 : 0;
                    childLists[i].add((d << 1) | w);
                    for (int e = g.head[u]; e != -1; e = g.next[e]) {
                        int v = g.to[e];
                        if (blocked[v] || v == p || seen[v] != stamp) continue;
                        stN[sp] = v;
                        stP[sp] = u;
                        stD[sp] = d + 1;
                        sp++;
                    }
                }
            }

            long[] allPacked = all.toArray();
            Arrays.sort(allPacked);
            int[] allPrefix = new int[allPacked.length + 1];
            for (int i = 0; i < allPacked.length; i++) {
                int u = unpackNode(allPacked[i]);
                allPrefix[i + 1] = allPrefix[i] + ((u <= n) ? 1 : 0);
            }

            ChildData[] children = new ChildData[deg];
            for (int i = 0; i < deg; i++) {
                int[] packed = childLists[i].toArray();
                Arrays.sort(packed);
                int[] pref = new int[packed.length + 1];
                for (int j = 0; j < packed.length; j++) pref[j + 1] = pref[j] + (packed[j] & 1);
                children[i] = new ChildData(packed, pref);
            }

            centroidData.add(new CentroidData(allPacked, allPrefix, children));

            blocked[centroid] = true;
            for (int i = 0; i < deg; i++) {
                int v = neigh[i];
                if (!blocked[v]) compStack.add(v);
            }
        }

        int[] acc = new int[expandedN + 1];

        int lo = 0, hi = n - 1, ans = hi;
        while (lo <= hi) {
            int mid = (lo + hi) >>> 1;
            Arrays.fill(acc, 0);
            int bestCount = 0;
            for (int ci = 0; ci < centroidData.size(); ci++) {
                CentroidData cd = centroidData.get(ci);
                long[] ap = cd.allPacked;
                int[] apref = cd.allPrefix;
                ChildData[] ch = cd.children;
                int deg = ch.length;
                int[] ptr = cd.workPtr;
                for (int i = 0; i < deg; i++) ptr[i] = ch[i].packed.length;
                int pAll = ap.length;
                for (int i = 0; i < ap.length; i++) {
                    int dist = unpackDist(ap[i]);
                    int t = mid - dist;
                    while (pAll > 0 && unpackDist(ap[pAll - 1]) > t) pAll--;
                    int sum = apref[pAll];
                    int childId = unpackChild(ap[i]);
                    if (childId != 0) {
                        int idx = childId - 1;
                        int p = ptr[idx];
                        int[] packedSub = ch[idx].packed;
                        while (p > 0 && (packedSub[p - 1] >>> 1) > t) p--;
                        ptr[idx] = p;
                        sum -= ch[idx].prefix[p];
                    }
                    int node = unpackNode(ap[i]);
                    int val = acc[node] + sum;
                    acc[node] = val;
                    if (val > bestCount) bestCount = val;
                }
            }
            if (bestCount >= required) {
                ans = mid;
                hi = mid - 1;
            } else {
                lo = mid + 1;
            }
        }
        return ans;
    }

    public static void main(String[] args) throws Exception {
        FastScanner fs = new FastScanner(System.in);
        int n = fs.nextInt();
        if (n == Integer.MIN_VALUE) return;
        int k = fs.nextInt();
        IntList rest = new IntList(2 * Math.max(1, n));
        while (true) {
            int x = fs.nextInt();
            if (x == Integer.MIN_VALUE) break;
            rest.add(x);
        }
        int mEdges = n - 1;
        int offset = 0;
        if (rest.size() == 1 + 2 * rest.get(0) && rest.get(0) == mEdges) {
            offset = 1;
        }
        int[][] edges = new int[mEdges][2];
        int need = 2 * mEdges;
        if (rest.size() - offset < need) throw new IllegalArgumentException("Insufficient edge data");
        for (int i = 0; i < mEdges; i++) {
            edges[i][0] = rest.get(offset + 2 * i);
            edges[i][1] = rest.get(offset + 2 * i + 1);
        }
        int res = treeCut(n, k, edges);
        System.out.print(res);
    }
}
