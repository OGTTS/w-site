FROM node:20-alpine
WORKDIR /app
# DonutBolt — single-process Node backend (no npm dependencies)
COPY package.json server.js index.html ./
COPY backend/config.js backend/auth.js backend/ledger.js backend/provablyFair.js backend/security.js ./backend/
COPY assets ./assets
COPY art ./art
RUN mkdir -p /app/data /app/uploads && chown -R node:node /app
ENV NODE_ENV=production
ENV PORT=8000
EXPOSE 8000
USER node
CMD ["node", "server.js"]
