import java.util.*;

public class Solution {

    public static int treeCut(int n, int k, int[][] edges) {
        if (n <= 1) return 0;
        if (n - k <= 1) return 0;

        List<List<Integer>> adj = new ArrayList<>();
        for (int i = 0; i <= n; i++) adj.add(new ArrayList<>());
        for (int[] e : edges) {
            adj.get(e[0]).add(e[1]);
            adj.get(e[1]).add(e[0]);
        }

        int[][] dist = new int[n + 1][];
        for (int c = 1; c <= n; c++) {
            dist[c] = bfs(c, n, adj);
        }

        int ans = n - 1;

        // Even diameters: try each vertex as center with radius r -> diameter 2r
        for (int c = 1; c <= n; c++) {
            int[] cnt = new int[n];
            for (int v = 1; v <= n; v++) cnt[dist[c][v]]++;
            int kept = 0;
            for (int r = 0; r < n; r++) {
                kept += cnt[r];
                if (n - kept <= k) {
                    ans = Math.min(ans, 2 * r);
                    break;
                }
            }
        }

        // Odd diameters: try each edge as center with radius r -> diameter 2r+1
        for (int[] e : edges) {
            int u = e[0], v = e[1];
            int[] cnt = new int[n];
            for (int x = 1; x <= n; x++) {
                cnt[Math.min(dist[u][x], dist[v][x])]++;
            }
            int kept = 0;
            for (int r = 0; r < n; r++) {
                kept += cnt[r];
                if (n - kept <= k) {
                    ans = Math.min(ans, 2 * r + 1);
                    break;
                }
            }
        }

        return ans;
    }

    private static int[] bfs(int src, int n, List<List<Integer>> adj) {
        int[] d = new int[n + 1];
        Arrays.fill(d, -1);
        Deque<Integer> q = new ArrayDeque<>();
        q.add(src);
        d[src] = 0;
        while (!q.isEmpty()) {
            int u = q.poll();
            for (int v : adj.get(u)) {
                if (d[v] == -1) {
                    d[v] = d[u] + 1;
                    q.add(v);
                }
            }
        }
        return d;
    }
}
